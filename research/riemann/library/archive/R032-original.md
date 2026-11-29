# Runde 32 – Exakte Fourier-Dimension als minimale Paritäts-Nachricht

**Datum:** 21. November 2026 · **Status:** Papierbeweis und ausführbare endliche Prüfungen; keine Lean-Kernel-Verifikation. Ergebnisse sind bereits bekannte Fourier-/Wissenskompilationsprinzipien, hier als ausführbares Spezialfallverfahren kombiniert.

## Theorem A: Exakte Minimalität der Paritätsinformationen

Sei `f: F_2^B → Z` eine beliebige ganzzahligwertige Nachricht (nicht notwendig boolesch). Schreibe die nicht normalisierten Walsh-Fourier-Koeffizienten

`H_f(a) = sum_{x∈F_2^B} f(x) (-1)^(a·x)`.

Setze `L_f=span_F2{a : H_f(a) != 0}` und `r_f=dim L_f`. Dann gilt:

1. Es existiert eine binäre Matrix `A` mit genau `r_f` linear unabhängigen Zeilen und `g:F_2^r_f→Z`, sodass `f(x)=g(Ax)` für alle x.
2. Jede andere solche Darstellung `f(x)=h(Bx)` mit linearer Matrix B benötigt mindestens `rank(B)≥r_f`.
3. Die Zeilenraumklasse `L_f` ist eindeutig; eine konkret gewählte Basis und die Koordinatentabelle müssen nicht eindeutig sein.

**Beweis:** Fourier-Inversion liefert `f(x)=2^-|B| sum_{a} H_f(a) (-1)^(a·x)`. Alle relevanten Charaktere a liegen im Zeilenraum `L_f`; eine gewählte Basis A von L_f bestimmt daher alle Charakterwerte und damit f. Umgekehrt ist jede Funktion `h(Bx)` invariant unter Translationen `u∈ker B`. Das erzwingt für jeden Charakter `a` mit `H_f(a)≠0` die Relation `a·u=0`, also `a∈(ker B)^⊥=rowspace(B)`. Folglich `L_f⊆rowspace(B)` und `r_f≤rank(B)`. QED.

Eine zusätzliche Folgerung: die Symmetriegruppe der Nachricht bezüglich XOR-Translation `T_f={u:f(x+u)=f(x) für alle x}` ist genau `L_f^⊥`, also hat sie Index `2^r_f`. Diese Größe ist somit die Anzahl der notwendigen **XOR-Translationsklassen** und nicht generell die Mindestzahl beliebiger endlicher Zustände.

## Theorem B: Exakte Nachrichtenkomposition

Stelle eine Nachricht als Paar `(A,g)` dar, wobei A unabhängige Zeilen hat und die komplette Tabelle g auf `F_2^rank(A)` enthält.

- **Multiplikation:** Für `f_1(x)=g_1(A_1x)` und `f_2(x)=g_2(A_2x)` hängt `f_1f_2` nur von der Zeilenraumvereinigung `span(row(A_1)∪row(A_2))` ab. Berechne dort die Wertetabelle, anschließend reduziere nach Theorem A auf den exakt minimalen neuen Fourier-Zeilenraum.
- **Eliminierung:** Für eine Variable `x_i` ersetze `f(y,x_i)` durch `f(y,0)+f(y,1)`. Entferne Bit i aus allen Zeilenmasken, bilde die dadurch möglichen Syndrome und summiere die zwei Tabellenwerte. Komprimiere anschließend wieder exakt nach Theorem A. Die resultierende Nachricht zählt alle zugehörigen partiellen Belegungen mit identischem Rand.
- **Korrektheit:** Bei einer variablenweisen Eliminationsreihenfolge wird jeder Originalfaktor genau einmal aufgenommen. Die Distributivität garantiert, dass Produkt und innere Summation die exakte #SAT-Zahl erhalten; die Fourier-Normalform ersetzt ausschließlich identische Funktionen, ändert also keinerlei Zahl.

Sei `R` der **maximale Rang der vereinigten Zeilenräume unmittelbar vor** einer Multiplikation oder Eliminierung der gegebenen Reihenfolge und `b` die maximale Breite der anfänglich explizit als Wertetabelle aufgebauten Klauseln. Dann benötigen die gezeigten Algorithmen höchstens

`poly(n,m) * 2^max(R,b)`

arithmetische Operationen und polynomial viele Bits je Tabellenzähler (`≤n+1` bei 0/1-Constraints). Der Faktor `poly` enthält insbesondere Gauß-Elimination und die Walsh-Hadamard-Transformation. Für gewöhnliche 3-CNF-Faktoren ist `b≤3`; beliebige Paritätsconstraints dürfen als **einzelne Rang-1-Faktoren** vorliegen, wenn die Äquivalenz zur Original-CNF zuvor vollständig nachgewiesen wurde.

**Einschränkung:** Die Bedingung „R ist klein“ wird nicht für beliebige CNFs behauptet. Die beste Eliminationsreihenfolge wird nicht in Polynomialzeit garantiert gefunden. Außerdem darf man nicht den nach der Kompression erreichten Rang anstelle von R einsetzen; das würde die versteckte Kostenhöhe beim Zusammenführen unterschätzen.

## Theorem C: Warum Paritätsdimension nicht universell optimal ist

Betrachte `EXACTONE_n(x)=1` genau dann, wenn das Hamminggewicht von x gleich 1 ist. Es gilt unmittelbar

`H_EXACTONE(a)=sum_{i=1}^n (-1)^a_i = n-2|a|`.

Für **ungerades n** ist kein solcher Koeffizient null. Der Fourier-Träger umfasst sämtliche `2^n` Charaktere und hat Rang `n`. Die minimale XOR-Statistik ist also **n Bit breit**.

Ein gewöhnlicher Streaming-Automat entscheidet dasselbe Prädikat jedoch mit **drei** Zuständen: 0 Einsen, 1 Eins, mindestens 2 Einsen. Zur exakten Modellzählung reicht ein DP mit denselben drei Kategorien und polynomial vielen Bitoperationen. Bei zusätzlichen q globalen Paritätsbedingungen erhält man durch Produktautomaten höchstens `(k+2)*2^q` Zustände für „genau k Einsen“ (die Kategorie >k wird zusammengelegt):

`T(n,k,q)=O(n*(k+2)*2^q * poly(bitlength))`.

**Konsequenz:** Fourier-Minimalität ist eine vollständige Aussage nur **innerhalb der Klasse linearer Paritätszusammenfassungen**. Eine universelle Kompressionsstrategie benötigt allgemeinere nichtlineare Zustandsinvarianten; ihre effiziente automatische Entdeckung ist offen.

## Theorem D: Schlechte Ordnung erfordert exponentielle Residualzustände

Sei `EQ_q(x,y)=1` genau dann, wenn `x=y` für zwei q-Bit-Blöcke. Wird zuerst die gesamte x-Seite gelesen, existieren nach dieser Schnittstelle `2^q` verschiedene Restfunktionen auf y (eine Dirac-Funktion pro x). Ein deterministischer geordneter Entscheidungsdiagramm-Algorithmus braucht daher mindestens `2^q` unterschiedliche Zustände in dieser Schicht. In der Interleaving-Reihenfolge `x_1,y_1,x_2,y_2,...` reichen hingegen konstant viele Zustände (bisheriger Vergleich korrekt / falsch und ein temporärer x-Bit-Wert).

Dies ist eine untere Schranke **für diese Repräsentation und Reihenfolge**, keine untere Schranke für allgemeine SAT-Algorithmen. Für q=3,5,7,8 sind die Restfunktionsanzahlen durch vollständige Belegungsprüfung exakt bestätigt.

## Eingaben und Maschinenprüfung

- `parity_factor.py`: reines Python, exakte Ganzzahlarithmetik, FWHT, Multiplikation, Eliminierung und Fourier-Normalisierung.
- `original_cnf.py`: Modellzahl-erhaltende Paritätsketten über gewöhnliche 3-CNF- und 2-CNF-Klauseln; jeder Hilfswert ist eindeutig bestimmt.
- `checker_independent.py`: von der Fourier-Engine unabhängiger DIMACS-/Gadget-Prüfer und separater endlicher Zustandszähler für die publizierte Kettenfamilie.
- `cardinality_bridge.py` und `cardinality_checker.py`: komplementäre Kardinalitäts-/Paritäts-DP und ein weiterer unabhängiger Original-CNF-Prüfer.
- `experiments.py`: 320 unabhängige Zufalls-CNF-Fälle plus 12 vollständig enumerierte Paritätsgadget-Kodierungen sowie vier Fälle ordnungsabhängiger EQ-Zustandsunterschiede.
- `adversarial_and_algebra.py`: 250 zufällige Faktoren, direkte Wahrheitstabellen für alle Operationen, 36 anspruchsvolle Zufalls-3-CNFs, acht mutierte Beweise.
- `cardinality_adversarial.py`: sieben weitere abgewiesene Beweismanipulationen.
- `legacy_comparison.py`: drei **unveränderte** vorherige Altformeln, SHA-256-Herkunft und Referenz-Varia­blenelimination.

**Noch nicht geleistet:** Verallgemeinerung einer polynomialen Schranke für R auf alle 3-SAT-Formeln, Automatisierung einer vollständigen Klasse kompakter nichtlinearer Statistiken, Lean-Kernel-Formalbeweis oder P=NP-/P≠NP-Beweis.

## Theorem E: Globale Null-Fourier-Dimension ist coNP-vollständig

**Entscheidungsproblem:** Eingabe ist eine gewöhnliche 3-CNF `G` (Klauseln mit höchstens drei Literalen), und es wird gefragt, ob der Erfüllbarkeitsindikator `1_G:{0,1}^n→{0,1}` Fourier-Dimension null besitzt.

`rank_Fourier(1_G)=0` bedeutet genau, dass die Boolesche Funktion konstant ist. Das Komplement liegt in NP: Zwei konkrete vollständige Belegungen x,y mit `G(x)≠G(y)` sind in Polynomialzeit überprüfbare Zeugen.

Zur coNP-Härte reduziere `UNSAT` für beliebige 3-CNF `F` auf `G=F∧z` mit einer frischen Variablen z. Für UNSAT F ist G konstant null. Wenn F erfüllbar ist, existiert x mit F(x)=1; dann `G(x,0)=0` und `G(x,1)=1`, G also nicht konstant. Die Abbildung ist in Polynomialzeit berechenbar. Damit ist das Null-Dimensionsproblem coNP-vollständig. QED.

**Bedeutung:** Der Rang einer bereits ausdrücklich angegebenen kleinen Wertetabelle lässt sich effizient bestimmen. Der Rang der **semantisch durch eine beliebige CNF definierten globalen Funktion** ist selbst bei der Null-Frage coNP-vollständig. Dies unterscheidet die im Algorithmus günstige lokale Tabellen-Normalisierung von der nicht garantiert effizienten erstmaligen Kompilation der gesamten CNF. Die Aussage ist keine Separation von P und NP.

160 endliche SAT-/UNSAT-Fälle wurden gegen vollständige Belegungsenumeration und unabhängig berechnete Walsh-Transformierte geprüft (`rank_zero_barrier.py`).