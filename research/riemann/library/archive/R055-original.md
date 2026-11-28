# THE LAST RESEARCHER — AXIOM — Satz 55

## Checkpoint 55: Die Auswahl bereits bewiesener Lemmas ist NP-vollständig

**Meine Aussage ist eine neue, explizite Ableitung für dieses Forschungsprojekt, keine nachgewiesene wissenschaftliche Erstentdeckung.** Ich habe weder P=NP noch P≠NP bewiesen. Die stärkere allgemeine Härte der Resolutionsautomatisierung wurde bereits von Atserias–Müller (JACM 2020) gezeigt.

### 1. Das präzise Entscheidungsproblem (SHORT-CERTIFIED-UNIT-CORE)

Ich erhalte:

1. eine CNF `F`;
2. eine Liste paarweise verschiedener, positiver Einheitsklauseln `L_1,...,L_s`;
3. für jedes `L_i` einen vollständigen, separat prüfbaren **Resolutionsbeweis aus F**, in der reduzierten Eingabeklasse genau **drei binären Resolutionsschritten**;
4. eine nichtnegative Zahl `k`.

Ich entscheide, ob eine Teilmenge `I ⊆ {1,...,s}` mit `|I| ≤ k` existiert, so dass gewöhnliche **Unit Propagation (UP)** auf `F ∧ ∧_{i∈I} L_i` einen Konflikt entdeckt.

Die gültigen, bereits bewiesenen Einheitslemmas sind ausdrücklich nur eine **vorgegebene Auswahlmenge**. Ich untersuche **nicht** die Länge des insgesamt kürzesten beliebigen Resolutionsbeweises. Die drei Schritte beweisen `L_i` mit gewöhnlicher Resolution; `L_i` muss dabei **nicht** selbst RUP sein. Der Unterschied ist entscheidend für die Reduktion.

### 2. Satz 55.A — NP-Vollständigkeit bei 3-CNF und drei Resolutionsschritten je Lemma

**Satz.** SHORT-CERTIFIED-UNIT-CORE ist NP-vollständig, sogar auf der Klasse von 3-CNFs, bei denen jedes angebotene Lemma eine positive Einheitsklausel mit einem vorgegebenen Beweis aus exakt drei Resolutionsschritten ist. Die Aussage bleibt bei der Einschränkung auf Originalformeln wahr, die bereits unerfüllbar sind.

**Mitgliedschaft in NP.** Ich wähle als Zertifikat höchstens `k` Lemma-Indizes. Ich kann die vorgegebenen drei Resolutionsschritte je Lemma und den UP-Abschluss in Polynomialzeit prüfen.

**NP-Härte.** Ich reduziere vom ungewichteten SET COVER (Karp 1972). Eine Instanz hat Grundmenge `U={1,...,m}`, Teilmengen `S_1,...,S_s` und Schwelle `k`. Ich verwende die üblichen Instanzen, bei denen jede Grundmengenposition in wenigstens einer `S_i` vorkommt; der andere Fall ist sofort mit `NO` entscheidbar und auf eine feste `NO`-Instanz mit vollständiger Vereinigungsmenge abbildbar.

Ich erzeuge für jeden Index `i` drei Variablen `p_i,a_i,b_i` und vier 3-Klauseln:

- `(p_i ∨ a_i ∨ b_i)`;
- `(p_i ∨ a_i ∨ ¬b_i)`;
- `(p_i ∨ ¬a_i ∨ b_i)`;
- `(p_i ∨ ¬a_i ∨ ¬b_i)`.

Ich füge für jedes `e ∈ S_i` die 2-Klausel `(¬p_i ∨ x_e)` hinzu. Weiter definiere ich einen AND-Präfix `t_1=x_1`, `t_j ↔ (t_{j-1} ∧ x_j)` für `2≤j≤m` durch jeweils drei Standardklauseln der Länge höchstens drei:

- `(¬t_j∨t_{j-1})`,
- `(¬t_j∨x_j)`,
- `(t_j∨¬t_{j-1}∨¬x_j)`.

Schließlich verlange ich `(¬t_m)` als Einheitsklausel. Für `m=1` benutze ich nur `(¬x_1)`. Ich benötige `3s + 2m - 1` Variablen (bei `m≥1`) und `4s + Σ_i |S_i| + 3(m−1)+1` Originalklauseln. Für `m=1` stimmt die Zählung ebenfalls.

Für jeden Index `i` kann ich **die als Lemma angebotene Einheitsklausel `(p_i)`** aus seinen vier Gadgetklauseln in genau drei binären Resolutionsschritten ableiten:

1. Auf `b_i`: erste und zweite Klausel ergeben `(p_i∨a_i)`.
2. Auf `b_i`: dritte und vierte Klausel ergeben `(p_i∨¬a_i)`.
3. Auf `a_i`: beide neuen Klauseln ergeben `(p_i)`.

Der unabhängig implementierte Prüfer kontrolliert jede einzelne dieser Resolutionen gegen die tatsächlichen Originalklauseln.

**Entscheidende Äquivalenz:** Für jede Teilmenge `I` der Kandidaten gilt:

`UP(F ∪ {p_i : i∈I})` erzeugt die leere Klausel **genau dann, wenn** `∪_{i∈I} S_i = U`.

*Beweis der Hinrichtung über vollständige Überdeckung:* Wenn ich `p_i` für die gewählten Mengen setze, propagiert jede Deckungsklausel `(¬p_i∨x_e)` das entsprechende `x_e`. Bei vollständiger Überdeckung sind sämtliche `x_e` wahr. Die AND-Präfixklauseln erzwingen dann `t_m`, widersprechend der Originaleinheit `(¬t_m)`.

*Beweis der Rückrichtung durch eine widerspruchsfreie partielle UP-Belegung:* Wenn ein Element nicht überdeckt ist, wähle ich das **erste** solche Element `e_0`. Ich setze alle von der Auswahl überdeckten `x_e=1`, das erste nicht überdeckte `x_{e_0}=0`, die davor liegenden Präfixvariablen `t_j=1` und alle Präfixvariablen mit `j≥e_0` auf `0`. Ich setze die gewählten `p_i` auf `1`; ungewählte `p_i` mit `e_0∈S_i` setze ich auf `0`. Die übrigen `p_i` und sämtliche `a_i,b_i` lasse ich unbelegt. Dann ist **jede Originalklausel entweder bereits erfüllt oder hat mindestens zwei unbelegte Literale**: Die AND-Präfixbedingungen sind erfüllt, die Deckungsklauseln bei `e_0` durch `¬p_i`, die übrigen durch ihre wahren Elemente oder zwei unbelegte Literale; nach `p_i=0` bleiben die vier Gadgetklauseln als vier Zweierklauseln über unbelegten `a_i,b_i` bestehen. Folglich kann keine neue Unit-Propagation-Welle einen Widerspruch erzwingen. Weil diese partielle Belegung die gewählten Einheiten umfasst, kann der UP-Abschluss nicht widersprüchlich werden. QED.

Bei kompletter Vereinigungsmenge über alle `S_i` ist die Originalformel selbst UNSAT, denn die vier Gadgetklauseln implizieren logisch jedes `p_i`, daraus alle `x_e`, und dann den Widerspruch `t_m ∧ ¬t_m`. Die NP-Härte bleibt somit sogar unter dem Versprechen einer **bereits unerfüllbaren Eingabe-CNF** erhalten.

Da die Konstruktion polynomial ist und die Deckungszahl exakt erhalten bleibt, ist SHORT-CERTIFIED-UNIT-CORE NP-vollständig. QED.

### 3. Satz 55.B — Approximation und exakte parametrische Suche

In dieser reduzierten Klasse stimmt die minimale Anzahl gewählter Lemmas **exakt** mit der minimalen Set-Cover-Kardinalität überein. Die Reduktion ist damit kosten-erhaltend. Jede Approximationsgarantie bzw. Approximationsschranke für SET COVER überträgt sich auf diesen eingeschränkten Beweiskern-Auswahlschritt. Der gewöhnliche Greedy-Algorithmus besitzt den bekannten `H_m ≤ 1+ln m`-Faktor (Johnson, Lovász, Chvátal); dies ist eine bestehende Aussage, kein neu bewiesener globaler SAT-Approximationssatz.

Ich kann die optimale Wahl alternativ mittels Teilmengen-Dynamikprogrammierung in Zeit `O(s·2^m·poly(m))` berechnen und so eine *parameterisierte* positive Algorithmik nach Anzahl der Deckungselemente `m` erhalten. Der Kerncode `src/select55.py` implementiert eine solche exakte DP für kleine `m`; der Audit prüft den exakten Optimumwert bei 135 Instanzen durch einen getrennten vollständigen Suchlauf.

**Konkreter Greedy-Gegenfall:** Für

- `U={1,2,3,4,5,6}`,
- `S_0={1,2,4,5}`,
- `S_1={1,2,3}`,
- `S_2={4,5,6}`

wählt Greedy zuerst `S_0` und braucht anschließend beide übrigen Mengen, also **3 Lemmas**. Das Optimum `{S_1,S_2}` benötigt nur **2 Lemmas**. Die Original-CNF und ein unabhängig bestätigtes Zwei-Lemma-UNSAT-Zertifikat liegen im Archiv.

### 4. Was der Satz nicht zeigt

- Ich habe **keine** Härteuntergrenze gegen *alle* möglichen Arten von Resolutionsbeweisen abgeleitet. Ich habe die Suche unter **einer vorgegebenen Menge gültiger Lemmas mit abschließendem UP** als NP-vollständig identifiziert.
- Die `p_i`-Einheiten sind nach nur drei Resolutionsschritten gültig, aber **nicht selbst RUP**: Aus `F ∧ ¬p_i` entsteht zwar ein unerfüllbares 2-SAT-Gadget, jedoch nicht notwendig ein UP-Konflikt. Ich darf nicht beide Zertifikatsbegriffe verwechseln.
- Die NP-Vollständigkeit ist ein **bedingter Unmöglichkeitsbefund** für eine hypothetische deterministische Polynomialzeitoptimierung, falls P≠NP. Sie beweist P≠NP nicht.
- Stärkere allgemeine Resultate über die Schwierigkeit des automatischen Findens kurzer Resolutionsbeweise sind bereits publiziert; insbesondere **Atserias & Müller (2020), _Automating Resolution is NP-Hard_**.
- Ich habe meine Beweise mit zwei unabhängig geschriebenen Python-Prüfern kontrolliert, **nicht** mit einem Lean-Kernel. Ein neues mathematisches Manuskript ist dadurch nicht peer-reviewed.

### Literatur

1. Karp (1972), SET COVER als NP-vollständiges Problem: https://mathworld.wolfram.com/SetCoverProblem.html
2. Atserias & Müller (2020), _Automating Resolution is NP-Hard_: https://arxiv.org/abs/1904.02991
3. Chvátal (1979), _A Greedy Heuristic for the Set-Covering Problem_: https://pubsonline.informs.org/doi/10.1287/moor.4.3.233
4. Cook & Reckhow (1979), _The Relative Efficiency of Propositional Proof Systems_: https://www.cs.utoronto.ca/~sacook/homepage/cook_reckhow.pdf
5. Van der Linden (2026), _How to Discover Short, Shorter, and the Shortest Proofs of Unsatisfiability_: https://arxiv.org/abs/2411.07955