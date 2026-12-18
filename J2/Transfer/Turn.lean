module

public import J2.Transfer.Translated
public import J2.Crossing.Row

/-! # Following successive faces in a translated chart -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {E F A B D L r t c : ℤ} {n : ℕ} {z : K} {f g j : Polynomial K}
  {a b p q : ℤ}

/-- Bound the next row by the last vertex of the previous row. -/
theorem Layer.turn (h : Layer a b E P A f) (k : Layer p q E P D g)
    (hb : 0 < b) (hq : 0 < q) (ht : 0 < b*p-a*q) :
    q*A-(b*p-a*q)*(f.rootMultiplicity 0:ℤ) ≤ b*D ∧
      g.natDegree ≤ f.rootMultiplicity 0 := by
  rw [row_order_zero]
  have hc := Polynomial.coeff_natTrailingDegree_ne_zero.mpr (h.ne hb)
  rw [← h.row] at hc
  obtain ⟨m,hm,hm'⟩ := profile_hit (i := 1) hc
  change m 1 = (col _).natTrailingDegree at hm'
  rw [h.row] at hm'
  obtain ⟨hm,he⟩ := mem_face_iff.mp hm
  have hl := k.top.bound _ hm
  rw [wt_inward,hm'] at he hl
  have h₀ : q*A-(b*p-a*q)*(f.natTrailingDegree:ℤ) ≤ b*D := by
    linear_combination b*hl - q*he
  refine ⟨h₀,?_⟩
  obtain ⟨u,hu,he',hu'⟩ := k.top.faceCol_term (neg_ne_zero.mpr hq.ne')
  rw [faceCol,k.row] at hu'
  have hl' := h.top.bound _ hu
  rw [wt_inward,hu'] at he' hl'
  apply Int.ofNat_le.mp
  apply le_of_mul_le_mul_left _ ht
  linear_combination h₀ + q*hl' - b*he'

namespace Arc

/-- A chain of consecutive nonconstant rows in one translated chart.
The height remains positive until the terminating row. -/
inductive Route {τ : ℤ} (P : Plane K) (E r : ℤ) : Arc K τ → ℤ → Polynomial K → Prop where
  | first {v : Arc K τ} {A f} (h : v.Focus P E r A f) : Route P E r v A f
  | step {v u : Arc K τ} {A D f g} (h : Route P E r v A f)
      (hs : u.s = v.s) (hy : u.V = v.V) (ht : 0 < v.b*u.a-v.a*u.b)
      (k : Layer u.a u.b (r-u.s*E) (u.chart r P) D g)
      (hd : 0 < D) (hg : 0 < g.natDegree) (he : g.natDegree = f.rootMultiplicity 0)
      (ha : v.b*D = u.b*A-(v.b*u.a-v.a*u.b)*g.natDegree) : Route P E r u D g

variable {τ : ℤ} {v : Arc K τ}

theorem Route.rows (h : Route P E r v A f) :
    Top v.outer P r ∧ v.s*E < r ∧ Layer v.a v.b (r-v.s*E) (v.chart r P) A f ∧
    0 < A ∧ 0 < f.natDegree := by
  induction h with
  | first h => exact ⟨h.outerTop,h.outerPos,h.innerTop,h.innerPos,h.degPos⟩
  | step _ hs _ _ k hd hg _ _ ih =>
    exact ⟨by rw [outer,hs]; exact ih.1,by rw [hs]; exact ih.2.1,k,hd,hg⟩

def Along (P : Plane K) (E r : ℤ) (Q : Plane K) (F B : ℤ) (τ : ℤ := 1) : Prop :=
  ∀ ⦃v : Arc K τ⦄ ⦃A : ℤ⦄ ⦃f : Polynomial K⦄, Route P E r v A f → v.Estimate E A Q F B

end Arc

end J2
