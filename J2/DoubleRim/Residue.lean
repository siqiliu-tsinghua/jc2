module

public import J2.DoubleRim.Division
public import J2.Residue.Two

/-! # A two-direction bound for all reduced numerators -/

@[expose] public section
noncomputable section
namespace J2.Rim
open Polynomial

variable {K : Type*} [Field K] {P Q R S : Plane K}
    {d a b c : K} {m n i j k l : ℕ} {f g : K[X]}
open Residue

theorem vertical_degree (h : Rim m P d) : Bound (axis 1) P (↑(2*m:ℕ)) := by
  by_cases hn : P = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨l,hl⟩ := top_exists (axis 1) hn
  apply hl.bound.mono
  obtain ⟨w,hw⟩ := MvPolynomial.support_nonempty.mpr hl.ne
  obtain ⟨hw,he⟩ := mem_face_iff.mp hw
  rw [wt_axis] at he
  rw [← he] at hl ⊢
  have hh := h.leading (i := w 0) hl.bound
    (by rw [entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hw)
  omega

/-- A moment at infinity with an arbitrary numerator obeys this
bound as soon as both polynomials admit the same pair of directions. -/
theorem vanish (hp : MonicY P (2*m)) (hu : Rim m P d) (hq : Rim n Q d)
    (hm : 0 < m) (hn : m ≤ n) (hi : n < i+m) (N : ℕ) :
    AtIndex P Q (2*m) N i 0 := by
  obtain ⟨W,_,hr,hh⟩ := divide hp hu hq hq.vertical_degree hn hm
  refine ⟨_,_,whole hp hh ⟨W,by ring⟩ N,?_⟩
  by_contra he
  have h := hr.leading (hh.mono (by omega : (↑(2*m:ℕ):ℤ)-1 ≤ ↑(2*m-1:ℕ))) he
  omega

end J2.Rim
