# Runde 31 – Exakte Frontier-Rang-Grenze für #SAT

**Mathematischer Satz (bewiesen, nicht Lean-kernelverifiziert).** Die Aussage ist eine Spezialisierung klassischer dynamischer Programmierung über Schnittstellen/Faktorgraphen; sie beansprucht keine wissenschaftliche Erstentdeckung.

## Voraussetzungen

Sei `F` eine endliche CNF über `n` Variablen. Ersetze eine Menge **klauseldisjunkter, vollständig erkannter 3-XOR-Blöcke** durch die logisch äquivalenten Paritätsgleichungen (beim Ersetzen jeder einzelnen Viererklauselgruppe ist deren Äquivalenz direkt durch acht Belegungen prüfbar). Die verbleibenden Originalklauseln bleiben als gewöhnliche ODER-Constraints erhalten. Tautologische Klauseln dürfen ersatzlos gelöscht werden, da sie alle Belegungen erfüllen; widersprüchliche leere Klauseln ergeben unmittelbar Modellzahl null. Auch unbenutzte Variablen gehören zu den `n` Variablen und werden im Zähler berücksichtigt.

Fixiere eine Permutation `π=(π_1,...,π_n)`. Sei `P_t={π_1,...,π_t}` die bereits verarbeitete Variablenmenge. Definiere:

- `C_t`: die Menge aller verbleibenden gewöhnlichen Klauseln, die mindestens eine Variable in `P_t` **und** mindestens eine außerhalb `P_t` enthalten, `c_t=|C_t|`.
- `E_t`: die Menge aller extrahierten XOR-Gleichungen mit mindestens einer Variable auf **beiden Seiten** des Schnitts.
- `A_{t,P}`: binäre Matrix mit einer Zeile je XOR-Gleichung in `E_t` und einer Spalte je Variable in `P_t`, wobei ein Eintrag 1 bedeutet, dass die Variable in der Gleichung vorkommt.
- `ρ_t=rank_F2(A_{t,P})` und `w_π=max_{0≤t≤n}(c_t+ρ_t)`.

## Satz

Die exakte Anzahl erfüllender Belegungen `#SAT(F)` lässt sich bei gegebener Reihenfolge `π` mit

`O(poly(|F|) * 2^(w_π))` Bitoperationen bis auf einen weiteren polynomialen Faktor für Ganzzahlarithmetik und mit `O(poly(|F|) * 2^(w_π))` Platz berechnen. Die benötigte Bitlänge jedes DP-Zählers beträgt höchstens `n+1` (eine Tabellenzelle zählt höchstens `2^n` partielle Belegungen).

Die automatisch gewählte Reihenfolge darf mit beliebigen polynomialzeitlichen Heuristiken erzeugt werden. Der Nachweis der ausgewiesenen Breite erfolgt jedoch **für die tatsächlich gewählte und veröffentlichte Reihenfolge**. Es gibt keinen allgemeinen Nachweis einer logarithmisch kleinen Reihenfolge.

## Beweis

Ein Präfix von `t` Variablen erzeugt eine partielle Belegung `a`. Ein vollständig abgearbeiteter Constraint ist entweder erfüllt oder die Belegung wird verworfen. Für jede gewöhnliche, die Schnittstelle kreuzende Klausel reicht ein einzelnes Bit `s_C(a)`: Ob eine der bereits gelesenen Literale sie erfüllt. Ein XOR-Constraint über die Schnittstelle benötigt das partielle Syndrom

`u_e(a) = xor_{x∈P_t∩support(e)} a_x`.

Der gesamte XOR-Syndromvektor ist `u(a)=A_{t,P}a` und liegt in dessen Bild. **Es gibt höchstens `2^ρ_t` unterschiedliche Syndrome**, selbst wenn `E_t` sehr viele voneinander verschiedene XOR-Bedingungen enthält. Die Klausel-Erfüllungsbits besitzen höchstens `2^c_t` Ausprägungen. Damit kann die Menge der noch relevanten Präfixzustände höchstens `2^(c_t+ρ_t)` Werte annehmen.

Eine Tabelle ordnet jeder erreichten Kombination von ODER-Bits und XOR-Syndrom die Zahl passender Präfixbelegungen zu. Beim nächsten Variablenwert 0 oder 1 werden (i) neu beginnende Constraints initialisiert, (ii) offene Constraints aktualisiert und (iii) nun vollständig bearbeitete Constraints auf ihren Wahrheitswert geprüft. Ungültige Übergänge werden verworfen, gültige Präfixzählungen exakt addiert. Vollständig abgearbeitete Constraints werden nie wieder gelesen. Zwei Präfixe mit identischem Zustand besitzen damit für jede zukünftige Suffixbelegung denselben Akzeptanzwert. Induktiv ist der Zähler korrekt.

Pro Schritt gibt es höchstens zwei Übergänge je Tabellenzustand, und deren Prüfung ist polynomial in der Formellänge. Die Gesamtzeit ist somit `poly(|F|)*2^w`. Bei `t=n` sind alle Constraints abgeschlossen; die Summe der verbliebenen Zustandszähler ist `#SAT(F)`. QED.

## Beispiel: 500 offene XORs und trotzdem Breite drei

`F_m(x, y_i, z_i) = ∧_{i=1}^m [(x xor y_i xor z_i = b_i) AND (y_i OR z_i)]`.

Entscheide zuerst `x`, danach für jeden Index `i` die beiden Werte `y_i,z_i` hintereinander. Unmittelbar nach `x` sind zwar alle `m` XOR-Constraints über die Schnittstelle offen, aber **jede** Zeile der Präfixmatrix enthält nur denselben einen Eintrag von `x`. Also `ρ_1=1`, nicht `m`. Während eines einzelnen Paares kann maximal ein weiteres unabhängiges partielles XOR-Syndrom entstehen (`ρ≤2`) und maximal eine normale ODER-Klausel über die Schnittstelle laufen (`c≤1`). Folglich `w≤3`, unabhängig von `m`.

Da `y_i OR z_i` den Zustand 00 verbietet, gibt es bei vorgegebenem `x` pro i genau zwei oder eine mögliche Belegung, abhängig davon, ob `x xor b_i=1` oder 0. Deshalb

`#SAT(F_m)=2^(# {i:b_i=0})+2^(# {i:b_i=1})`.

Für `m=500` wurden nach zufälliger Umbenennung/Vorzeichenänderung aus der Original-CNF exakt **vier gleichzeitig erreichte DP-Zustände**, automatisch gewählte Breite `3`, `500` zugleich offene XORs und maximal partieller Rang `2` gemessen. Der unabhängig implementierte Original-CNF-Zähler ergibt dieselbe 78-stellige Zahl.

## Beispiel: globale Tseitin-Unerfüllbarkeit auf einem Prismengraphen

Jeder Knoten eines zusammenhängenden kubischen Graphen erhält eine XOR-Gleichung über die drei inzidenten Kantenvariablen. Für einen `2k`-Knoten-Prismengraphen ist der Rang des Knotensystems `2k-1`, bei konsistenter rechter Seite gibt es also `2^(3k-2k+1)=2^(k+1)` Belegungen. Bei ungerader Summe der rechten Seiten folgt durch Summieren aller Knotenbedingungen der Widerspruch `0=1`.

Für `k=150` enthält die resultierende *gewöhnliche* 3-CNF `450` Variablen, `1200` Klauseln und `300` XOR3-Blöcke. Die vom Solver gefundene Reihenfolge hat Breite 4, höchstens acht erreichte DP-Zustände, und sowohl der Original-CNF-Zähler als auch ein **anderer** Proofchecker bestätigen UNSAT durch Prüfung von 300 Original-3-CNF-Gadgets plus deren binärer XOR-Summe.

## Ein ausdrückliches Gegenbeispiel gegen universelle kleine Breite

`G_n = AND_{1≤i<j<k≤n} (x_i OR x_j OR x_k)` besitzt genau `1+n+binom(n,2)` erfüllende Belegungen: Es dürfen höchstens zwei Variablen 0 sein. Der exakte Zählwert ist also bereits durch eine triviale Formel in Polynomialzeit bekannt.

Trotzdem ist für **jede** Reihenfolge nach `t=floor(n/2)` Variablen die Anzahl über die Schnittstelle laufender Klauseln

`binom(n,3)-binom(t,3)-binom(n-t,3)=Θ(n^3)`.

Es liegen hier keine extrahierten XOR-Constraints vor, also ist `w_π` für jede Reihenfolge mindestens so groß. Für `n=20` sind dies **900** zugleich offene Klauseln bei gerade **211** Modellen. Die Behauptung „alle CNFs haben eine logarithmisch breite Frontier-Reihenfolge“ ist deshalb für unsere Definition **falsch**. Das zeigt nur die Begrenztheit dieses Parameters, nicht die Unmöglichkeit anderer Polynomialzeitalgorithmen für SAT.

## Vergleich mit baumförmiger Elimination

`w_π` ist ein Parameter der **linearen** Abfolge. Eine beliebig verzweigte Baumzerlegung oder Min-Degree-Variable-Elimination kann wesentlich günstigere Zwischenfaktoren besitzen. Genau das zeigt das unveränderte Runde-30-Original `connected_60_global.cnf` mit 1498 Variablen und 4400 Klauseln: Unser getesteter Frontier-Aufbau liefert Breite 56 und `UNKNOWN`, während die unabhängige Original-CNF-Elimination Breite 3 erzielt und exakt zählt.

## Grenzen

- Der Satz ist eine **parameterisierte** obere Schranke; die Parameter `w_π` oder primaler Eliminationsbreite sind bei allgemeinen 3-CNFs nicht garantiert klein.
- Eine kurze Beschreibung der Modellzahl oder ihres Werts ist kein Beweis für einen polynomial schnellen **Konstruktionsalgorithmus**.
- Auch die automatische Suche nach einer optimalen Reihenfolge wird nicht als polynomial lösbar behauptet.
- Endliche Python-Tests und ein unabhängiger Python-Zertifikatsprüfer ersetzen keinen Lean-Kernel-Beweis.
- Keine Aussage über `P=NP` wird abgeleitet.

### Verwandte Arbeiten

- *Compilation and Fast Model Counting beyond CNF*, IJCAI 2024: https://ijcai.org/proceedings/2024/367
- *A Faster Algorithm for Propositional Model Counting Parameterized by Incidence Treewidth*: https://pmc.ncbi.nlm.nih.gov/articles/PMC7326555/
- *New width parameters for SAT and #SAT*: https://www.sciencedirect.com/science/article/pii/S0004370221000114