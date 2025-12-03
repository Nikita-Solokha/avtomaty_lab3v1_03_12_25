package main

import (
	"bufio"
	"fmt"
	"math"
	"os"
	"sort"
	"strings"
)

// Set — упрощённое представление множества строк (состояний)
type Set map[string]bool

func NewSet(ss ...string) Set {
	s := make(Set)
	for _, v := range ss {
		s[v] = true
	}
	return s
}

func (s Set) Add(v string)      { s[v] = true }
func (s Set) Has(v string) bool { return s[v] }
func (s Set) Delete(v string)   { delete(s, v) }
func (s Set) Keys() []string {
	keys := make([]string, 0, len(s))
	for k := range s {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func (s Set) Union(other Set) Set {
	res := NewSet()
	for k := range s {
		res[k] = true
	}
	for k := range other {
		res[k] = true
	}
	return res
}

func (s Set) Intersect(other Set) Set {
	res := NewSet()
	for k := range s {
		if other.Has(k) {
			res.Add(k)
		}
	}
	return res
}

func (s Set) Len() int {
	return len(s)
}

func (s Set) Copy() Set {
	res := NewSet()
	for k := range s {
		res[k] = true
	}
	return res
}

func (s Set) String() string {
	return formatStateSet(s)
}

// NFA — недетерминированный конечный автомат
type NFA struct {
	States      Set
	Alphabet    Set
	StartState  string
	FinalStates Set
	Transitions map[string]map[string]Set
}

func NewNFA() *NFA {
	return &NFA{
		States:      make(Set),
		Alphabet:    make(Set),
		FinalStates: make(Set),
		Transitions: make(map[string]map[string]Set),
	}
}

func (nfa *NFA) AddTransition(from, symbol, to string) {
	if nfa.Transitions[from] == nil {
		nfa.Transitions[from] = make(map[string]Set)
	}
	if nfa.Transitions[from][symbol] == nil {
		nfa.Transitions[from][symbol] = NewSet()
	}
	nfa.Transitions[from][symbol].Add(to)
	nfa.States.Add(from)
	nfa.States.Add(to)
	if symbol != "e" {
		nfa.Alphabet.Add(symbol)
	}
}

func (nfa *NFA) Copy() *NFA {
	newNFA := NewNFA()
	newNFA.States = nfa.States.Copy()
	newNFA.Alphabet = nfa.Alphabet.Copy()
	newNFA.StartState = nfa.StartState
	newNFA.FinalStates = nfa.FinalStates.Copy()

	for from, symMap := range nfa.Transitions {
		for sym, toSet := range symMap {
			for to := range toSet {
				newNFA.AddTransition(from, sym, to)
			}
		}
	}
	return newNFA
}

func (nfa *NFA) EpsilonClosure(states Set) Set {
	// Стек для обхода в глубину
	stack := make([]string, 0, len(states))
	visited := make(Set) // Чтобы не ходить по кругу
	closure := NewSet()  // Результат: все состояния, достижимые по ε

	// Шаг 1: Добавляем все начальные состояния в стек и результат
	for state := range states {
		stack = append(stack, state)
		closure.Add(state)
		visited.Add(state)
	}

	// Шаг 2: Пока есть что обрабатывать
	for len(stack) > 0 {
		// Берём состояние из стека (последнее добавленное)
		state := stack[len(stack)-1]
		stack = stack[:len(stack)-1]

		// Смотрим все ε-переходы из этого состояния
		if epsTrans, ok := nfa.Transitions[state]["e"]; ok {
			for next := range epsTrans {
				// Если ещё не посещали это состояние
				if !visited.Has(next) {
					visited.Add(next)           // Отмечаем как посещённое
					closure.Add(next)           // Добавляем в результат
					stack = append(stack, next) // Кладём в стек для обработки
				}
			}
		}
	}
	return closure
}

func (nfa *NFA) Move(states Set, symbol string) Set {
	result := NewSet()
	for state := range states {
		if transMap, ok := nfa.Transitions[state]; ok {
			if toSet, ok := transMap[symbol]; ok {
				result = result.Union(toSet)
			}
		}
	}
	return result
}

// RemoveEpsilon — удаляет ВСЕ ε-переходы (возвращает новый НКА без ε)
func (nfa *NFA) RemoveEpsilon() *NFA {
	fmt.Println("\n" + strings.Repeat("🔄", 60))
	fmt.Println("           ЭТАП 1: УДАЛЕНИЕ ВСЕХ ε-ПЕРЕХОДОВ (КОРРЕКТНЫЙ АЛГОРИТМ)")
	fmt.Println(strings.Repeat("🔄", 60))

	newNFA := NewNFA()
	newNFA.Alphabet = nfa.Alphabet.Copy()
	newNFA.States = nfa.States.Copy()
	newNFA.StartState = nfa.StartState

	// 1. F′ = { q ∈ Q | ε-closure(q) ∩ F ≠ ∅ }
	fmt.Println("\n1. Определение новых конечных состояний:")
	for q := range nfa.States {
		ec := nfa.EpsilonClosure(NewSet(q))
		if ec.Intersect(nfa.FinalStates).Len() > 0 {
			newNFA.FinalStates.Add(q)
			fmt.Printf("   %s становится конечным: ε-closure(%s) = %s ∩ F = %s ≠ ∅\n",
				q, q, ec, nfa.FinalStates)
		}
	}

	// 2. δ′(q, a) = ε-closure( Move( ε-closure(q), a ) )
	fmt.Println("\n2. Построение новых переходов:")
	for q := range nfa.States {
		ecQ := nfa.EpsilonClosure(NewSet(q))
		fmt.Printf("   Для состояния %s: ε-closure = %s\n", q, ecQ)

		for _, a := range nfa.Alphabet.Keys() {
			moveSet := nfa.Move(ecQ, a)
			if moveSet.Len() == 0 {
				continue
			}
			targetSet := nfa.EpsilonClosure(moveSet)

			fmt.Printf("     По символу '%s': Move(%s, %s) = %s\n", a, ecQ, a, moveSet)
			fmt.Printf("                ε-closure(%s) = %s\n", moveSet, targetSet)

			for r := range targetSet {
				newNFA.AddTransition(q, a, r)
				fmt.Printf("     Добавлен переход: δ'(%s, %s) = %s\n", q, a, r)
			}
		}
	}

	// 3. Копируем существующие не-ε переходы
	fmt.Println("\n3. Копирование существующих не-ε переходов:")
	for q := range nfa.States {
		if transMap, ok := nfa.Transitions[q]; ok {
			for sym, toSet := range transMap {
				if sym != "e" { // Не копируем ε-переходы
					for to := range toSet {
						// Проверяем, не добавлен ли уже такой переход
						alreadyExists := false
						if newTransMap, ok := newNFA.Transitions[q]; ok {
							if newToSet, ok := newTransMap[sym]; ok {
								if newToSet.Has(to) {
									alreadyExists = true
								}
							}
						}
						if !alreadyExists {
							newNFA.AddTransition(q, sym, to)
							fmt.Printf("   Скопирован переход: %s --%s--> %s\n", q, sym, to)
						}
					}
				}
			}
		}
	}

	fmt.Printf("\n✅ Построен НКА без ε-переходов.\n")
	fmt.Printf("   Состояния: %s\n", strings.Join(newNFA.States.Keys(), ", "))
	fmt.Printf("   Финальные: %s\n", strings.Join(newNFA.FinalStates.Keys(), ", "))
	fmt.Printf("   Алфавит: %s\n", strings.Join(newNFA.Alphabet.Keys(), ", "))

	return newNFA
}

// DFA — детерминированный конечный автомат
type DFA struct {
	States      Set
	Alphabet    Set
	StartState  string
	FinalStates Set
	Transitions map[string]map[string]string
}

// Determinize — алгоритм подмножеств для преобразования НКА в ДКА
func (nfa *NFA) Determinize() *DFA {
	fmt.Println("\n" + strings.Repeat("🎯", 60))
	fmt.Println("           ЭТАП 2: ДЕТЕРМИНИЗАЦИЯ (АЛГОРИТМ ПОДМНОЖЕСТВ)")
	fmt.Println(strings.Repeat("🎯", 60))

	// Шаг 1: Начальное состояние ДКА = начальное состояние НКА (без ε-замыкания)
	startSet := NewSet(nfa.StartState)
	startName := formatStateSet(startSet)

	dfa := &DFA{
		States:      NewSet(startName),   // Множество состояний ДКА
		Alphabet:    nfa.Alphabet.Copy(), // Алфавит тот же
		StartState:  startName,           // Начальное состояние
		FinalStates: NewSet(),            // Пока нет конечных
		Transitions: make(map[string]map[string]string),
	}

	// Шаг 2: Если начальное состояние НКА было конечным, то и в ДКА оно конечное
	if nfa.FinalStates.Has(nfa.StartState) {
		dfa.FinalStates.Add(startName)
	}

	// Шаг 3: Очередь для обработки состояний ДКА (BFS)
	queue := []Set{startSet}
	visited := map[string]Set{startName: startSet} // Чтобы не обрабатывать дважды

	fmt.Printf("\nНачальное состояние ДКА: %s = %s\n", startName, startSet)

	// Шаг 4: Основной цикл — пока есть необработанные состояния
	for len(queue) > 0 {
		// Берём первое состояние из очереди
		currentSet := queue[0]
		queue = queue[1:]
		currentName := formatStateSet(currentSet)

		fmt.Printf("\nОбрабатываем состояние ДКА: %s = %s\n", currentName, currentSet)

		// Шаг 5: Для каждого символа алфавита
		for _, sym := range nfa.Alphabet.Keys() {
			// Вычисляем Move(S, a) — все состояния, куда можно перейти по символу sym
			moveSet := nfa.Move(currentSet, sym)

			if moveSet.Len() == 0 {
				fmt.Printf("  По символу '%s': Move(%s, %s) = ∅\n", sym, currentSet, sym)
				continue
			}

			// Шаг 6: Получаем новое состояние ДКА (без ε-замыкания, т.к. ε уже удалены)
			nextSet := moveSet
			nextName := formatStateSet(nextSet)

			fmt.Printf("  По символу '%s': Move(%s, %s) = %s\n", sym, currentSet, sym, nextSet)

			// Шаг 7: Добавляем переход в таблицу ДКА
			if dfa.Transitions[currentName] == nil {
				dfa.Transitions[currentName] = make(map[string]string)
			}
			dfa.Transitions[currentName][sym] = nextName
			fmt.Printf("    Добавлен переход: δ(%s, %s) = %s\n", currentName, sym, nextName)

			// Шаг 8: Если это новое состояние ДКА
			if _, exists := visited[nextName]; !exists {
				dfa.States.Add(nextName)       // Добавляем в множество состояний
				visited[nextName] = nextSet    // Помечаем как посещённое
				queue = append(queue, nextSet) // Добавляем в очередь для обработки

				// Шаг 9: Проверяем, является ли конечным
				// Конечное в ДКА, если содержит хотя бы одно конечное состояние НКА
				isFinal := false
				for state := range nextSet {
					if nfa.FinalStates.Has(state) {
						isFinal = true
						break
					}
				}
				if isFinal {
					dfa.FinalStates.Add(nextName)
					fmt.Printf("    Состояние %s - КОНЕЧНОЕ (содержит %v ∩ F ≠ ∅)\n",
						nextName, nextSet.Intersect(nfa.FinalStates))
				}
			}
		}
	}

	// Шаг 10: Добавляем состояние-ловушку для полноты ДКА
	dfa = dfa.addTrapState()

	fmt.Printf("\n✅ Построен ДКА.\n")
	fmt.Printf("   Состояния ДКА: %s\n", strings.Join(dfa.States.Keys(), ", "))
	fmt.Printf("   Финальные ДКА: %s\n", strings.Join(dfa.FinalStates.Keys(), ", "))

	return dfa
}

func (dfa *DFA) addTrapState() *DFA {
	// Проверяем, нужно ли добавлять ловушку
	needTrap := false

	// Проверяем все состояния и символы
	for state := range dfa.States {
		if dfa.Transitions[state] == nil {
			dfa.Transitions[state] = make(map[string]string)
		}
		for _, sym := range dfa.Alphabet.Keys() {
			if dfa.Transitions[state][sym] == "" {
				needTrap = true
				break
			}
		}
		if needTrap {
			break
		}
	}

	if needTrap {
		trap := "∅"
		dfa.States.Add(trap)
		dfa.Transitions[trap] = make(map[string]string)

		// Все переходы из ловушки ведут в ловушку
		for _, sym := range dfa.Alphabet.Keys() {
			dfa.Transitions[trap][sym] = trap
		}

		// Заполняем все неопределенные переходы
		for state := range dfa.States {
			if state == trap {
				continue
			}
			if dfa.Transitions[state] == nil {
				dfa.Transitions[state] = make(map[string]string)
			}
			for _, sym := range dfa.Alphabet.Keys() {
				if dfa.Transitions[state][sym] == "" {
					dfa.Transitions[state][sym] = trap
				}
			}
		}
		fmt.Println("\n⚠️ Добавлено состояние-ловушка '∅' для полноты ДКА")
	}

	return dfa
}

// --- SVG визуализация ---

func (nfa *NFA) GenerateSVG(filename, title string) {
	states := nfa.States.Keys()
	sort.Strings(states)

	svg := `<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE svg PUBLIC "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd">
<svg width="1000" height="800" xmlns="http://www.w3.org/2000/svg">
  <style>
    .state { fill: white; stroke: black; stroke-width: 3; }
    .final-state { fill: white; stroke: black; stroke-width: 3; }
    .final-state-double { fill: none; stroke: black; stroke-width: 3; }
    .transition { fill: none; stroke: black; stroke-width: 2; }
    .arrow { fill: black; }
    .label { font-family: Arial; font-size: 16px; fill: blue; }
    .state-label { font-family: Arial; font-size: 20px; fill: black; text-anchor: middle; dominant-baseline: central; }
    .title { font-family: Arial; font-size: 24px; fill: black; text-anchor: middle; }
  </style>
  
  <rect width="100%" height="100%" fill="white"/>
  
  <text x="500" y="40" class="title">` + title + `</text>
`

	centerX, centerY := 500, 400
	radius := 250
	angle := 2 * math.Pi / float64(len(states))
	statePositions := make(map[string]struct{ x, y int })

	for i, state := range states {
		currentAngle := float64(i) * angle
		x := centerX + int(float64(radius)*math.Cos(currentAngle))
		y := centerY + int(float64(radius)*math.Sin(currentAngle))
		statePositions[state] = struct{ x, y int }{x, y}
	}

	for from, symMap := range nfa.Transitions {
		for sym, toSet := range symMap {
			for to := range toSet {
				fromPos := statePositions[from]
				toPos := statePositions[to]
				label := sym
				if sym == "e" {
					label = "ε"
				}
				if from == to {
					svg += drawSelfLoopSVG(fromPos.x, fromPos.y, label)
				} else {
					svg += drawTransitionSVG(fromPos.x, fromPos.y, toPos.x, toPos.y, label, false)
				}
			}
		}
	}

	for state, pos := range statePositions {
		if nfa.FinalStates.Has(state) {
			svg += fmt.Sprintf(`  <circle cx="%d" cy="%d" r="35" class="final-state-double"/>\n`, pos.x, pos.y)
		}
		svg += fmt.Sprintf(`  <circle cx="%d" cy="%d" r="30" class="state"/>\n`, pos.x, pos.y)
		svg += fmt.Sprintf(`  <text x="%d" y="%d" class="state-label">%s</text>\n`, pos.x, pos.y, state)
		if state == nfa.StartState {
			angle := math.Atan2(float64(pos.y-centerY), float64(pos.x-centerX))
			startX := pos.x - int(40*math.Cos(angle))
			startY := pos.y - int(40*math.Sin(angle))
			endX := pos.x - int(30*math.Cos(angle))
			endY := pos.y - int(30*math.Sin(angle))
			svg += drawArrowSVG(startX, startY, endX, endY)
		}
	}

	svg += "</svg>"

	filename = filename + ".svg"
	file, err := os.Create(filename)
	if err != nil {
		fmt.Printf("❌ Ошибка создания SVG: %v\n", err)
		return
	}
	defer file.Close()

	_, err = file.WriteString(svg)
	if err != nil {
		fmt.Printf("❌ Ошибка записи SVG: %v\n", err)
		return
	}

	fmt.Printf("✅ SVG сохранён: %s\n", filename)
}

func drawTransitionSVG(x1, y1, x2, y2 int, label string, bidirectional bool) string {
	dx := float64(x2 - x1)
	dy := float64(y2 - y1)
	length := math.Sqrt(dx*dx + dy*dy)
	if length == 0 {
		return ""
	}
	dx /= length
	dy /= length
	startX := float64(x1) + 30*dx
	startY := float64(y1) + 30*dy
	endX := float64(x2) - 30*dx
	endY := float64(y2) - 30*dy
	midX := (startX + endX) / 2
	midY := (startY + endY) / 2
	offset := 20.0
	labelX := midX - dy*offset
	labelY := midY + dx*offset
	arrowEndX := endX - 10*dx
	arrowEndY := endY - 10*dy
	return fmt.Sprintf(`  <line x1="%.0f" y1="%.0f" x2="%.0f" y2="%.0f" class="transition"/>
  %s
  <text x="%.0f" y="%.0f" class="label" text-anchor="middle" dominant-baseline="central">%s</text>
`, startX, startY, endX, endY,
		drawArrowSVG(int(arrowEndX), int(arrowEndY), int(endX), int(endY)),
		labelX, labelY, label)
}

func drawSelfLoopSVG(x, y int, label string) string {
	return fmt.Sprintf(`  <circle cx="%d" cy="%d" r="25" class="transition" transform="translate(0, -40)"/>
  %s
  <text x="%d" y="%d" class="label" text-anchor="middle" dominant-baseline="central">%s</text>
`, x, y, drawArrowSVG(x+20, y-40, x+25, y-40), x, y-60, label)
}

func drawArrowSVG(x1, y1, x2, y2 int) string {
	dx := float64(x2 - x1)
	dy := float64(y2 - y1)
	length := math.Sqrt(dx*dx + dy*dy)
	if length == 0 {
		return ""
	}
	dx /= length
	dy /= length
	arrowSize := 10.0
	angle := math.Pi / 6
	arrowX1 := float64(x2) - arrowSize*math.Cos(math.Atan2(dy, dx)-angle)
	arrowY1 := float64(y2) - arrowSize*math.Sin(math.Atan2(dy, dx)-angle)
	arrowX2 := float64(x2) - arrowSize*math.Cos(math.Atan2(dy, dx)+angle)
	arrowY2 := float64(y2) - arrowSize*math.Sin(math.Atan2(dy, dx)+angle)
	return fmt.Sprintf(`  <polygon points="%.0f,%.0f %.0f,%.0f %d,%d" class="arrow"/>`,
		arrowX1, arrowY1, arrowX2, arrowY2, x2, y2)
}

func (dfa *DFA) GenerateSVG(filename, title string) {
	states := dfa.States.Keys()
	sort.Strings(states)

	svg := `<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE svg PUBLIC "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd">
<svg width="1200" height="800" xmlns="http://www.w3.org/2000/svg">
  <style>
    .state { fill: white; stroke: black; stroke-width: 3; }
    .final-state { fill: white; stroke: black; stroke-width: 3; }
    .final-state-double { fill: none; stroke: black; stroke-width: 3; }
    .transition { fill: none; stroke: black; stroke-width: 2; }
    .arrow { fill: black; }
    .label { font-family: Arial; font-size: 16px; fill: blue; }
    .state-label { font-family: Arial; font-size: 16px; fill: black; text-anchor: middle; dominant-baseline: central; }
    .title { font-family: Arial; font-size: 24px; fill: black; text-anchor: middle; }
  </style>
  
  <rect width="100%" height="100%" fill="white"/>
  
  <text x="600" y="40" class="title">` + title + `</text>
`

	statePositions := make(map[string]struct{ x, y int })
	cols := 3
	for i, state := range states {
		row := i / cols
		col := i % cols
		x := 200 + col*300
		y := 150 + row*200
		statePositions[state] = struct{ x, y int }{x, y}
	}

	for from, symMap := range dfa.Transitions {
		for sym, to := range symMap {
			fromPos := statePositions[from]
			toPos := statePositions[to]
			if from == to {
				svg += drawSelfLoopSVG(fromPos.x, fromPos.y, sym)
			} else {
				svg += drawTransitionSVG(fromPos.x, fromPos.y, toPos.x, toPos.y, sym, false)
			}
		}
	}

	for state, pos := range statePositions {
		if dfa.FinalStates.Has(state) {
			svg += fmt.Sprintf(`  <rect x="%d" y="%d" width="90" height="60" class="final-state-double"/>\n`, pos.x-45, pos.y-30)
		}
		svg += fmt.Sprintf(`  <rect x="%d" y="%d" width="80" height="50" class="state"/>\n`, pos.x-40, pos.y-25)
		display := state
		if len(display) > 15 {
			display = display[:12] + "..."
		}
		svg += fmt.Sprintf(`  <text x="%d" y="%d" class="state-label">%s</text>\n`, pos.x, pos.y, display)
		if state == dfa.StartState {
			svg += drawArrowSVG(pos.x-60, pos.y, pos.x-40, pos.y)
			svg += fmt.Sprintf(`  <text x="%d" y="%d" class="label" text-anchor="middle" dominant-baseline="central">start</text>\n`, pos.x-80, pos.y)
		}
	}

	svg += "</svg>"

	filename = filename + ".svg"
	file, err := os.Create(filename)
	if err != nil {
		fmt.Printf("❌ Ошибка SVG: %v\n", err)
		return
	}
	defer file.Close()

	_, err = file.WriteString(svg)
	if err != nil {
		fmt.Printf("❌ Ошибка записи SVG: %v\n", err)
		return
	}

	fmt.Printf("✅ SVG сохранён: %s\n", filename)
}

func (dfa *DFA) GenerateTransitionTableSVG(filename, title string) {
	states := dfa.States.Keys()
	symbols := dfa.Alphabet.Keys()
	sort.Strings(states)
	sort.Strings(symbols)

	svg := `<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE svg PUBLIC "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd">
<svg width="1000" height="600" xmlns="http://www.w3.org/2000/svg">
  <style>
    .table { font-family: Arial; font-size: 14px; }
    .header { fill: #2E7D32; font-weight: bold; }
    .cell { fill: black; }
    .final-state { fill: #D32F2F; font-weight: bold; }
    .start-state { fill: #1976D2; font-weight: bold; }
    .title { font-family: Arial; font-size: 24px; fill: black; text-anchor: middle; }
    .state-cell { fill: #E8F5E8; }
  </style>
  
  <rect width="100%" height="100%" fill="white"/>
  
  <text x="500" y="40" class="title">` + title + `</text>
`

	startX, startY := 100, 80
	cellWidth, cellHeight := 120, 40

	svg += fmt.Sprintf(`  <rect x="%d" y="%d" width="%d" height="%d" fill="#C8E6C9" stroke="black"/>`,
		startX, startY, cellWidth, cellHeight)
	svg += fmt.Sprintf(`  <text x="%d" y="%d" class="header" text-anchor="middle" dominant-baseline="central">Состояние</text>`,
		startX+cellWidth/2, startY+cellHeight/2)

	for i, sym := range symbols {
		x := startX + cellWidth*(i+1)
		svg += fmt.Sprintf(`  <rect x="%d" y="%d" width="%d" height="%d" fill="#C8E6C9" stroke="black"/>`,
			x, startY, cellWidth, cellHeight)
		svg += fmt.Sprintf(`  <text x="%d" y="%d" class="header" text-anchor="middle" dominant-baseline="central">%s</text>`,
			x+cellWidth/2, startY+cellHeight/2, sym)
	}

	for i, state := range states {
		y := startY + cellHeight*(i+1)
		stateClass := "cell"
		if dfa.FinalStates.Has(state) {
			stateClass = "final-state"
		}
		if state == dfa.StartState {
			stateClass = "start-state"
		}

		svg += fmt.Sprintf(`  <rect x="%d" y="%d" width="%d" height="%d" fill="#E8F5E8" stroke="black"/>`,
			startX, y, cellWidth, cellHeight)
		svg += fmt.Sprintf(`  <text x="%d" y="%d" class="%s" text-anchor="middle" dominant-baseline="central">%s</text>`,
			startX+cellWidth/2, y+cellHeight/2, stateClass, state)

		for j, sym := range symbols {
			x := startX + cellWidth*(j+1)
			target := "∅"
			if dfa.Transitions[state] != nil {
				if t, ok := dfa.Transitions[state][sym]; ok && t != "" {
					target = t
				}
			}
			svg += fmt.Sprintf(`  <rect x="%d" y="%d" width="%d" height="%d" fill="white" stroke="black"/>`,
				x, y, cellWidth, cellHeight)
			svg += fmt.Sprintf(`  <text x="%d" y="%d" class="cell" text-anchor="middle" dominant-baseline="central">%s</text>`,
				x+cellWidth/2, y+cellHeight/2, target)
		}
	}

	legendY := startY + cellHeight*(len(states)+2)
	svg += fmt.Sprintf(`  <text x="%d" y="%d" class="start-state">● Начальное состояние</text>`, startX, legendY)
	svg += fmt.Sprintf(`  <text x="%d" y="%d" class="final-state">● Финальное состояние</text>`, startX+200, legendY)

	svg += "</svg>"

	filename = filename + ".svg"
	file, err := os.Create(filename)
	if err != nil {
		fmt.Printf("❌ Таблица: %v\n", err)
		return
	}
	defer file.Close()
	_, err = file.WriteString(svg)
	if err != nil {
		fmt.Printf("❌ Запись таблицы: %v\n", err)
		return
	}
	fmt.Printf("✅ Таблица сохранена: %s\n", filename)
}

func formatStateSet(s Set) string {
	states := s.Keys()
	if len(states) == 0 {
		return "∅"
	}
	return "{" + strings.Join(states, ",") + "}"
}

// ======== ВВОД ========

func readSet(prompt string) Set {
	fmt.Print(prompt + " (через пробел): ")
	scanner := bufio.NewScanner(os.Stdin)
	scanner.Scan()
	return NewSet(strings.Fields(scanner.Text())...)
}

func readTransitions() map[string]map[string][]string {
	fmt.Println("Введите переходы: из символ состояние_1 [состояние_2 ...]")
	fmt.Println("Пример: q0 a q1   или   q0 e q1 (для ε)")
	fmt.Println("Пустая строка — конец.")
	trans := make(map[string]map[string][]string)
	scanner := bufio.NewScanner(os.Stdin)
	for {
		fmt.Print("> ")
		scanner.Scan()
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			break
		}
		parts := strings.Fields(line)
		if len(parts) < 3 {
			fmt.Println("⚠️ Минимум: из символ состояние")
			continue
		}
		from, sym, toStates := parts[0], parts[1], parts[2:]
		if sym == "eps" || sym == "ε" {
			sym = "e"
		}
		if trans[from] == nil {
			trans[from] = make(map[string][]string)
		}
		trans[from][sym] = append(trans[from][sym], toStates...)
	}
	return trans
}

func printAutomataTable(nfa *NFA, name string) {
	fmt.Printf("\n%s:\n", name)
	fmt.Println(strings.Repeat("-", 40))
	fmt.Printf("Состояния: %s\n", strings.Join(nfa.States.Keys(), ", "))
	fmt.Printf("Алфавит: %s\n", strings.Join(nfa.Alphabet.Keys(), ", "))
	fmt.Printf("Начальное состояние: %s\n", nfa.StartState)
	fmt.Printf("Конечные состояния: %s\n", strings.Join(nfa.FinalStates.Keys(), ", "))

	fmt.Println("\nТаблица переходов:")
	states := nfa.States.Keys()
	symbols := nfa.Alphabet.Keys()
	allSymbols := append([]string{"e"}, symbols...)

	fmt.Printf("%-10s", "δ")
	for _, sym := range allSymbols {
		displaySym := sym
		if sym == "e" {
			displaySym = "ε"
		}
		fmt.Printf(" | %-15s", displaySym)
	}
	fmt.Println()
	fmt.Println(strings.Repeat("-", 10+len(allSymbols)*18))

	for _, state := range states {
		fmt.Printf("%-10s", state)
		for _, sym := range allSymbols {
			var targets []string
			if transMap, ok := nfa.Transitions[state]; ok {
				if toSet, ok := transMap[sym]; ok {
					targets = toSet.Keys()
				}
			}
			if len(targets) == 0 {
				fmt.Printf(" | %-15s", "∅")
			} else {
				fmt.Printf(" | %-15s", strings.Join(targets, ","))
			}
		}
		fmt.Println()
	}
}

func printDFATable(dfa *DFA, name string) {
	fmt.Printf("\n%s:\n", name)
	fmt.Println(strings.Repeat("-", 40))
	fmt.Printf("Состояния: %s\n", strings.Join(dfa.States.Keys(), ", "))
	fmt.Printf("Алфавит: %s\n", strings.Join(dfa.Alphabet.Keys(), ", "))
	fmt.Printf("Начальное состояние: %s\n", dfa.StartState)
	fmt.Printf("Конечные состояния: %s\n", strings.Join(dfa.FinalStates.Keys(), ", "))

	fmt.Println("\nТаблица переходов ДКА:")
	states := dfa.States.Keys()
	symbols := dfa.Alphabet.Keys()

	fmt.Printf("%-20s", "δ")
	for _, sym := range symbols {
		fmt.Printf(" | %-10s", sym)
	}
	fmt.Println()
	fmt.Println(strings.Repeat("-", 20+len(symbols)*12))

	for _, state := range states {
		fmt.Printf("%-20s", state)
		for _, sym := range symbols {
			target := "∅"
			if transMap, ok := dfa.Transitions[state]; ok {
				if t, ok := transMap[sym]; ok && t != "" {
					target = t
				}
			}
			fmt.Printf(" | %-10s", target)
		}
		fmt.Println()
	}
}

func main() {
	fmt.Println("=== Лабораторная работа №3: Детерминизация НКА с ε-переходами ===")
	fmt.Println()

	// Ввод
	fmt.Print("Алфавит Σ (без ε, через пробел): ")
	scanner := bufio.NewScanner(os.Stdin)
	scanner.Scan()
	alphabet := NewSet(strings.Fields(scanner.Text())...)

	states := readSet("Множество состояний Q")
	var start string
	fmt.Print("Начальное состояние q₀: ")
	fmt.Scanln(&start)

	// Читаем оставшийся символ новой строки
	bufio.NewReader(os.Stdin).ReadBytes('\n')

	finals := readSet("Заключительные состояния F")

	fmt.Println("\nПереходы:")
	rawTrans := readTransitions()

	// Создаем NFA
	nfa := NewNFA()
	nfa.States = states
	nfa.Alphabet = alphabet
	nfa.StartState = start
	nfa.FinalStates = finals

	for from, symMap := range rawTrans {
		for sym, toList := range symMap {
			for _, to := range toList {
				nfa.AddTransition(from, sym, to)
			}
		}
	}

	fmt.Println("\n" + strings.Repeat("=", 60))
	fmt.Println("                       РЕЗУЛЬТАТЫ")
	fmt.Println(strings.Repeat("=", 60))

	// 1. Выводим и сохраняем исходный NFA
	fmt.Println("\n1. ИСХОДНЫЙ ε-НКА:")
	printAutomataTable(nfa, "Исходный автомат")
	nfa.GenerateSVG("1_original_nfa", "Исходный ε-НКА")

	// 2. Удаляем ε-переходы
	nfaNoEpsilon := nfa.RemoveEpsilon()
	printAutomataTable(nfaNoEpsilon, "НКА без ε-переходов")
	nfaNoEpsilon.GenerateSVG("2_nfa_no_epsilon", "НКА без ε-переходов")

	// 3. Детерминизируем НКА БЕЗ ε-переходов
	dfa := nfaNoEpsilon.Determinize()
	printDFATable(dfa, "Детерминированный конечный автомат (ДКА)")
	dfa.GenerateSVG("3_final_dfa", "Детерминированный конечный автомат (ДКА)")
	dfa.GenerateTransitionTableSVG("4_transition_table", "Таблица переходов ДКА")

	// Итог
	fmt.Println("\n" + strings.Repeat("✅", 60))
	fmt.Println("           РАБОТА ВЫПОЛНЕНА КОРРЕКТНО")
	fmt.Println(strings.Repeat("✅", 60))
	fmt.Println("\n📁 СОЗДАНЫ ФАЙЛЫ:")
	fmt.Println("   1_original_nfa.svg         — исходный ε-НКА")
	fmt.Println("   2_nfa_no_epsilon.svg       — НКА без ε-переходов")
	fmt.Println("   3_final_dfa.svg            — финальный ДКА")
	fmt.Println("   4_transition_table.svg     — таблица переходов ДКА")

	// Проверка цепочек
	fmt.Println("\n" + strings.Repeat("-", 60))
	fmt.Println("ПРОВЕРКА ЦЕПОЧЕК НА ДКА")
	fmt.Println(strings.Repeat("-", 60))

	scanner = bufio.NewScanner(os.Stdin)
	for {
		fmt.Print("\nВведите цепочку для проверки (пусто для выхода): ")
		scanner.Scan()
		input := scanner.Text()
		if input == "" {
			break
		}

		current := dfa.StartState
		path := []string{current}
		ok := true

		for i := 0; i < len(input); i++ {
			sym := string(input[i])
			if !dfa.Alphabet.Has(sym) {
				fmt.Printf("❌ Символ '%s' ∉ Σ = {%s}\n", sym, strings.Join(dfa.Alphabet.Keys(), ","))
				ok = false
				break
			}

			if trans, hasState := dfa.Transitions[current]; hasState {
				if next, hasTrans := trans[sym]; hasTrans {
					current = next
					path = append(path, current)
				} else {
					fmt.Printf("❌ Нет перехода из %s по '%s'\n", current, sym)
					ok = false
					break
				}
			} else {
				fmt.Printf("❌ Состояние %s без переходов\n", current)
				ok = false
				break
			}
		}

		if ok {
			if dfa.FinalStates.Has(current) {
				fmt.Printf("✅ Цепочка \"%s\" ДОПУСКАЕТСЯ ДКА\n", input)
				fmt.Printf("   Путь: %s\n", strings.Join(path, " → "))
			} else {
				fmt.Printf("❌ Цепочка \"%s\" НЕ ДОПУСКАЕТСЯ ДКА\n", input)
				fmt.Printf("   Путь: %s\n", strings.Join(path, " → "))
			}
		}
	}

	fmt.Println("\n" + strings.Repeat("=", 60))
	fmt.Println("                 ПРОГРАММА ЗАВЕРШЕНА")
	fmt.Println(strings.Repeat("=", 60))
}
