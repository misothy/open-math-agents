# THE LAST RESEARCHER – Runde 41: Satzsammlung und vollständige Beweise

**Status:** Kein Beweis für P = NP oder P ≠ NP. **0 Lean-Kernel-Kompilierungen.** Die folgenden Aussagen liegen im Bereich bekannter linearer Algebra, Codierungstheorie und Tseitin-Beweiskomplexität; ich behaupte keine neue mathematische Priorität.

## Satz A – Globale XOR-Widerlegungen

Sei `A ∈ F_2^{m×n}`, `b ∈ F_2^m`. Das Gleichungssystem `Ax=b` ist genau dann unerfüllbar, wenn `y∈F_2^m` existiert mit

`y^T A=0` und `y^T b=1`.

**Beweis.** Für jedes Lösungs-`x` wäre `0=y^TAx=y^Tb=1`, ein Widerspruch. Umgekehrt ist `Ax=b` genau dann lösbar, wenn `b` im Spaltenraum von `A` liegt; liegt `b` nicht darin, gibt es eine trennende lineare Funktionalzeile `y^T`, die den Spaltenraum annulliert, aber `y^Tb=1` erfüllt. Das folgt alternativ direkt aus Gauß-Elimination auf der erweiterten Matrix `[A|b]`, indem die originale Zeilenkombination jedes pivotiell eliminierten Nullzeile mit rechter Seite 1 mitgeführt wird. □

**Folgerung.** Die Suche nach *irgendeinem* Widerspruchszertifikat `y` ist polynomial. Dieses Zertifikat ist eine globale Paritätskombination, nicht notwendigerweise eine kurze Resolutionswiderlegung der als CNF ausgedrückten Formel.

## Satz B – Der *kleinste* XOR-Widerspruchskern ist NP-vollständig, sogar bei garantiert unerfüllbarem Eingabesystem

**Entscheidungsproblem MIN-XOR-CORE (mit UNSAT-Promise):** Eingabe `A,b,t`, wobei `Ax=b` garantiert unerfüllbar ist. Gibt es `y` mit `y^T A=0`, `y^Tb=1`, `|y|≤t`?

**NP-Zugehörigkeit:** `y` ist ein polynomial prüfbarer Zeuge.

**NP-Schwere (vollständig explizite Reduktion):** Ausgangspunkt ist binäres Syndrome Decoding: Für eine Binärmatrix `H∈F_2^{r×m}`, ein Syndrom `s∈F_2^r\{0}` und eine Schranke `t`, gibt es einen Binärvektor `z` mit `Hz=s` und `|z|≤t`? Dieses Problem ist NP-vollständig (Berlekamp–McEliece–van Tilborg, 1978). Ohne Einschränkung kann `t≤m` angenommen werden (ersetze andernfalls `t` durch `m`), daher ist die folgende Vergrößerung polynomial.

Füge `t+1` neue Spalten `q_0,...,q_t` und `t` neue Syndrome-Zeilen hinzu. Alte Spalten `h_j` werden zu `(h_j,0^t)`. Neue Spalten sind:

- für `t≥1`: `q_0=(s,e_1)`; für `1≤i<t`: `q_i=(0,e_i+e_{i+1})`; `q_t=(0,e_t)`.
- für `t=0`: nur `q_0=s`, ohne neue Zeilen.

Hier sind `e_i` die Einheitsvektoren des angefügten `t`-dimensionalen Raums. Die Zielfunktion ist `\tilde s=(s,0^t)`.

**Eigenschaft 1 (garantierte Erfüllbarkeit der Decoding-Gleichung):** Die Summe der neuen Spalten `q_0+...+q_t` ist `\tilde s`. Also existiert stets ein Decoding-Vektor des Gewichts `t+1`. Dieser Garantiezeuge ist unabhängig davon, ob die ursprüngliche Decoding-Instanz erfüllbar war.

**Eigenschaft 2 (Schwellwerterhaltung):** Die angefügten `t` Koordinaten verlangen `u_0=u_1=...=u_t` für die ausgewählten neuen Spalten. Jede Auswahl verwendet daher entweder **keine** neue Spalte oder **alle** neuen Spalten. Weil `t+1>t`, kann eine Lösung vom Gewicht höchstens `t` keine neuen Spalten verwenden. Daher gilt

`∃z: Hz=s, |z|≤t   ⇔   ∃w: \tilde H w=\tilde s, |w|≤t`.

Wähle nun eine invertierbare Zeilenoperation `U∈GL(r+t,F_2)`, die `U\tilde s=e_R` sendet, `R=r+t`. Bezeichne `B=U\tilde H`, und teile `B` in die ersten `R−1` Zeilen `B_0` und die letzte Zeile `b^T` auf. Setze `A=B_0^T`, sodass jede Spalte von `B` eine Gleichung im gesuchten XOR-System darstellt.

Dann ist eine Zeilenauswahl `y` genau dann widersprüchlich, wenn

`y^T A=0` und `y^T b=1  ⇔  B y=e_R  ⇔  \tilde H y=\tilde s`.

Damit ist `Ax=b` dank des Garantiezeugen aus Eigenschaft 1 **stets unerfüllbar**, und ein widersprüchlicher Zeilenkern der Größe höchstens `t` existiert genau dann, wenn die ursprüngliche Syndrome-Decoding-Instanz lösbar war. Die Konstruktion ist polynomial in `r,m,t≤m`.

Folglich ist MIN-XOR-CORE NP-vollständig auch unter der garantierten Unerfüllbarkeit. □

**Wichtige Nuance:** Diese Aussage betrifft *die Optimierung der Größe eines Widerspruchskerns*, **nicht** die Unerfüllbarkeitsentscheidung für XOR-Systeme. Letztere bleibt durch Gauß-Elimination polynomial lösbar.

## Satz C – Beliebig große, global unerfüllbare und lokal konsistente Gleichungssysteme

Sei `G=(V,E)` ein zusammenhängender ungerichteter Graph, dessen Ecken-Kanten-Inzidenzmatrix über `F_2` `A` ist, und sei `b∈F_2^V` mit ungerader Gesamtparität. Dann

1. ist `Ax=b` unerfüllbar;
2. ist die einzige von null verschiedene lineare Abhängigkeit der **Zeilen** von `A` die Summe sämtlicher Vertex-Zeilen;
3. folglich ist **jede echte Teilmenge der Vertex-Gleichungen gleichzeitig erfüllbar**;
4. die Größe des kleinsten Widerspruchskerns beträgt exakt `|V|`.

**Beweis.** Jede Spalte von `A` hat genau zwei Einsen, daher ist die XOR-Summe aller Vertex-Zeilen null. Die XOR-Summe aller rechten Seiten ist eins, somit Widerspruch. Falls eine Zeilenauswahl `U⊆V` eine homogene Abhängigkeit liefert, muss jede Kante entweder zwei oder null Endpunkte in `U` haben, d. h. keine Kante darf den Schnitt zwischen `U` und `V\U` überqueren. Da `G` zusammenhängend ist, gilt `U=∅` oder `U=V`. Damit existiert keine Abhängigkeit einer echten Teilmenge; deren Gleichungen sind folglich für jede rechte Seite lösbar. □

Dies ist eine klassische Eigenschaft von Tseitin-Widersprüchen und kein allgemeiner SAT-Härtesatz: Die globale lineare Elimination erkennt den Widerspruch weiterhin effizient.

## Satz D – Klauselminimal unerfüllbare 3-CNF von unbeschränkter Größe

Sei `G` ein **2-vertex-connected**, 3-regulärer Graph (nach Entfernung eines beliebigen Knotens ist der verbleibende Graph zusammenhängend). Wähle rechte Seiten mit ungerader Parität. Kodiere jede Vertex-Paritätsgleichung mit ihren exakt vier verbotenen 3-Klauseln.

Dann ist die resultierende 3-CNF **klauselminimal unerfüllbar**: Sie ist UNSAT, aber nach Löschen *jeder einzelnen* Klausel SAT.

**Beweis.** UNSAT folgt aus Satz C. Entferne eine beliebige verbietende Klausel der Vertex-Gleichung am Knoten `v`, die der verbotenen 3-Bit-Zuweisung `p` seiner inzidenten Kanten entspricht. Fixiere diese drei Kanten auf `p`. Jede der übrigen lokalen Paritätsbedingungen wird dadurch zu einer Gleichung auf den inneren Kanten von `G-v`. Da `G-v` zusammenhängend ist, sind diese übrigen Gleichungen genau dann lösbar, wenn die XOR-Summe ihrer rechten Seiten null ist. Nach Einbeziehen der drei fixierten Kanten ergibt sich diese XOR-Summe als `⊕_{w≠v} b_w ⊕ parity(p) = (1⊕b_v)⊕(1⊕b_v)=0`. Also existiert eine vollständige Belegung, die **alle** übrigen Gleichungen erfüllt und am Knoten `v` genau die verbotene lokale Zuweisung `p` verwendet. Sie verletzt exakt die entfernte Klausel innerhalb des Blocks für `v`, erfüllt aber alle restlichen CNF-Klauseln. □

Für die Tests wurde die Möbius-Ladder-Familie auf geraden `|V|≥6` verwendet: Ein Ring aus `|V|` Knoten plus jeweils eine Verbindung zum gegenüberliegenden Knoten. Diese Graphen sind kubisch, und der separate Prüfer testet die Zusammenhangseigenschaft nach Löschung jedes Knotens explizit.

## Satz E – Was die Resultate NICHT beweisen

- Kein allgemeiner SAT-Algorithmus wurde konstruiert.
- Die Größe eines minimalen XOR-Widerspruchs ist keine untere Schranke gegen Verfahren, die beliebige Gleichungen global addieren; sie entscheiden die konstruierte Familie in Polynomialzeit.
- Die NP-Schwere des minimalen Kerns ist eine klassische Codierungstheorie-Reduktion. Sie beweist **nicht** `P≠NP`.
- Aus der Anzahl erfüllbarer kleiner Teilsysteme folgt keine exponentielle Laufzeit für beliebige SAT-Verfahren.
- Eine formal verifizierte Lean-Kernel-Ausarbeitung wurde nicht erstellt.

## Quellen und Priorität

- Berlekamp, McEliece, van Tilborg (1978): *On the Inherent Intractability of Certain Coding Problems*, IEEE Transactions on Information Theory 24(3), 384–386, DOI 10.1109/TIT.1978.1055873. https://authors.library.caltech.edu/records/aw9vs-ann16
- MINIMUM UNSATISFYING LINEAR SUBSYSTEM, Complexity Compendium: https://www.csc.kth.se/~viggo/wwwcompendium/node209.html
- Tseitin-Systeme und Inzidenzmatrizen: https://pmc.ncbi.nlm.nih.gov/articles/PMC7326548/
- Exponentielle Resolution-Barrieren auf Tseitin: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2022.6