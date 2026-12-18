module

public import J2.Small360.Basis
public import J2.Minors.Diagonal
public import J2.Minors.Reflect
public import J2.Residue.FirstWidth

/-! # Moving Lagrange tests for sites of unequal order -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

def tests (p : K → K[X]) (s : Finset K) (r : ↥s) := moving p (s.erase r.val)

theorem low (p : K → K[X]) (hs : s.card = d+1) (r : ↥s) :
    Low (tests p s r) (d+1) := by
  apply (moving_bound p (s.erase r.val)).mono
  rw [Finset.card_erase_of_mem r.property]
  omega

theorem free (hp : ∀ z ∈ s, (p z).eval 0 = z) : FreeBorder (tests p s) := by
  intro v hv r
  have h (i : ↥s) : border (tests p s i) = nodes (s.erase i.val) :=
    moving_border fun w hw => hp w (Finset.mem_erase.mp hw).2
  simp only [h] at hv
  have hx := congrArg (eval r.val) hv
  rw [sum_values,eval_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_right (nodes_eval (by simp))

def hits (z : K) (r : ↥s) : ℕ := if z = r.val then 0 else 1

theorem depth_at (hp : ∀ z ∈ s, (p z).eval 0 = z) (hz : z ∈ s) (r : ↥s) :
    Depth z (p z) (hits z r) (tests p s r) := by
  have he : hits z r = if z ∈ s.erase r.val then 1 else 0 := by
    simp only [Finset.mem_erase,hz,and_true,hits]
    split_ifs <;> simp_all
  rw [he]
  exact moving_depth (fun w hw => hp w (Finset.mem_erase.mp hw).2) z

/-- At a node of order a, at most b, a test omitting that node has
enough extra vanishing to separate it from every other row. -/
def Cell (P Q : Plane K) (z : K) (m : ℕ) (p : K[X]) (a b : ℕ) : Prop :=
  ∀ {G : Plane K} {i j : ℕ} {v : K}, j ≤ 2 → i ≤ b →
    Depth z p j G → Value (center z P) (center z (G*Q)) m 512 i v →
    2*i ≤ 2*a+(b-a)*j → (v ≠ 0 ↔ i = a ∧ j = 0)

omit [Field K] in
theorem compare (hw : ∀ z ∈ s, w z ≤ b) (hz : z ∈ s) (r q : ↥s)
    (hi : 2*i ≤ w r.val+w q.val) :
    i ≤ b ∧ hits z r+hits z q ≤ 2 ∧
      2*i ≤ 2*w z+(b-w z)*(hits z r+hits z q) ∧
      (i = w z ∧ hits z r+hits z q = 0 ↔
        2*i = w r.val+w q.val ∧ r = q ∧ z = r.val) := by
  have hr := hw r.val r.property
  have hq := hw q.val q.property
  have ht := hw z hz
  have le (p : ↥s) : w p.val ≤ w z+(b-w z)*hits z p := by
    have := hw _ p.property
    unfold hits
    split
    · subst z; simp
    rw [mul_one]; omega
  refine ⟨by omega,?_,?_,?_⟩
  · unfold hits; split_ifs <;> decide
  · rw [mul_add]; have := le r; have := le q; omega
  constructor
  · rintro ⟨rfl,h₀⟩
    have he : z = r.val ∧ z = q.val := by
      simp only [hits] at h₀
      split_ifs at h₀ <;> simp_all
    have eq : r = q := Subtype.ext (he.1.symm.trans he.2)
    exact ⟨by rw [eq,he.2,two_mul],eq,he.1⟩
  rintro ⟨hi,rfl,rfl⟩
  exact ⟨by omega,by simp [hits]⟩

end J2.Cubic90
