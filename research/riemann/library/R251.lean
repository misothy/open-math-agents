import Std

/-! R251: exact weighted binary-tree optimum.
The actual incidence-DAG charging and finite-field fiber counting
are written in R251.md; these statements certify the tree optimization
used by both the lower bound and the emitter. -/
namespace RiemannR251

inductive Shape where
  | leaf : Shape
  | fork : Shape → Shape → Shape
  deriving Repr

def leaves : Shape → Nat
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def cost (w : Nat → Nat) : Shape → Nat
  | .leaf => 0
  | .fork a b => w (leaves a + leaves b) + cost w a + cost w b

theorem leaves_pos (t : Shape) : 0 < leaves t := by
  induction t with
  | leaf => simp [leaves]
  | fork a b ha hb => simp only [leaves]; omega

/-- An arithmetic table satisfying the lower inequalities bounds
every full binary tree, not just interval splits of a fixed tree. -/
theorem table_lower (w D : Nat → Nat) (h1 : D 1 = 0)
    (hstep : ∀ a b : Nat, 0 < a → 0 < b →
      D (a+b) ≤ w (a+b) + D a + D b) (t : Shape) :
    D (leaves t) ≤ cost w t := by
  induction t with
  | leaf => simp [leaves,cost,h1]
  | fork a b ha hb =>
    simp only [leaves,cost]
    have h := hstep (leaves a) (leaves b) (leaves_pos a) (leaves_pos b)
    omega

/-- The selected minimizing split reconstructs an exact witness. -/
theorem table_attain (w D : Nat → Nat) (h1 : D 1 = 0)
    (hstep : ∀ n : Nat, 1 < n →
      ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a+b=n ∧
        D n = w n + D a + D b) (fuel : Nat) :
    ∀ n : Nat, 0 < n → n ≤ fuel →
      ∃ t : Shape, leaves t = n ∧ cost w t = D n := by
  induction fuel with
  | zero =>
    intro n hn hb
    omega
  | succ f ih =>
    intro n hn hb
    by_cases h : n = 1
    · subst n
      exact ⟨.leaf,rfl,h1.symm⟩
    · obtain ⟨a,b,ha,hb',hs,hd⟩ := hstep n (by omega)
      obtain ⟨ta,hta,hca⟩ := ih a ha (by omega)
      obtain ⟨tb,htb,hcb⟩ := ih b hb' (by omega)
      refine ⟨.fork ta tb,?_,?_⟩
      · simp only [leaves,hta,htb,hs]
      · simp only [cost,hta,htb,hca,hcb,hs]
        omega

theorem exact_tree_optimum (w D : Nat → Nat) (h1 : D 1 = 0)
    (hl : ∀ a b : Nat, 0 < a → 0 < b →
      D (a+b) ≤ w (a+b) + D a + D b)
    (hu : ∀ n : Nat, 1 < n →
      ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a+b=n ∧
        D n = w n + D a + D b)
    (n : Nat) (hn : 0 < n) :
    (∀ t : Shape, leaves t = n → D n ≤ cost w t) ∧
    (∃ t : Shape, leaves t = n ∧ cost w t = D n) := by
  constructor
  · intro t ht
    have h := table_lower w D h1 hl t
    rw [ht] at h
    exact h
  · exact table_attain w D h1 hu n n hn (Nat.le_refl n)

def internal : Shape → Nat
  | .leaf => 0
  | .fork a b => 1 + internal a + internal b

def cherries : Shape → Nat
  | .leaf => 0
  | .fork .leaf .leaf => 1
  | .fork a b => cherries a + cherries b

theorem internal_exact (t : Shape) : internal t + 1 = leaves t := by
  induction t with
  | leaf => rfl
  | fork a b ha hb =>
    simp only [internal,leaves]
    omega

theorem cherry_bound (t : Shape) : 2 * cherries t ≤ leaves t := by
  induction t with
  | leaf => decide
  | fork a b ha hb =>
    cases a <;> cases b <;> simp only [cherries,leaves] at *
    all_goals omega

end RiemannR251

#print axioms RiemannR251.leaves_pos
#print axioms RiemannR251.table_lower
#print axioms RiemannR251.table_attain
#print axioms RiemannR251.exact_tree_optimum
#print axioms RiemannR251.internal_exact
#print axioms RiemannR251.cherry_bound
