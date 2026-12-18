module

public import J2.Twenty345.ThirdRow.Local
public import J2.Twenty345.ThirdRow.Conflict

/-! # Elimination of the third row of the last quintic profile -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.ThirdRow
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f F p W L : K[X]}
  {a b z J s α A : K} {P Q R : Plane K} {i j k n : ℕ}
variable {U : K[X]}

omit [CharZero K] in
theorem translate (he : correction 2 5 f U = 9*C J*(50*p-C A*pole F L)) (s : K) :
    correction 2 5 (f.comp (X+C s)) (U.comp (X+C s)) =
      9*C J*(50*p.comp (X+C s)-C A*pole (F.comp (X+C s)) (L.comp (X+C s))) := by
  simpa [correction,pole,derivative_comp] using congrArg (compRingHom (X+C s)) he

theorem exclude [IsAlgClosed K] (h : Input P Q R f J) (hp : coeffX P 1 = 0)
    (hs : f.comp (X+C s) = (X^5+C b)^3*(X^5+C (α*b))) (hb : b ≠ 0)
    (hα : 6*α^2-14*α+14 = 0) (hA : A ≠ 0) (hd : (coeffX P 3).natDegree ≤ 38)
    (h38 : ((coeffX P 3).comp (X+C s)).coeff 38 = -20*A)
    (h33 : ((coeffX P 3).comp (X+C s)).coeff 33 = -34*A*((3+α)*b))
    (ho : prescribed f (coeffX P 3) a) (ha : A = -25*a/2) : False := by
  let F : K[X] := (X-C s)^5+C b
  let L : K[X] := (X-C s)^5+C (α*b)
  have hα' : α ≠ 0 := by intro he; rw [he] at hα;norm_num at hα
  have hf : f = F^3*L := by
    have ht := congrArg (fun q : K[X] => q.comp (X-C s)) hs
    simpa only [F,L,comp_assoc,add_comp,pow_comp,mul_comp,X_comp,C_comp,sub_add_cancel,
      comp_X] using ht
  have hv := local_order h hp hf (single (s := s) rfl (mul_ne_zero hα' hb)) ho ha
  obtain ⟨U,hu⟩ := clear h hp hf hv
  have hw := translate hu s
  have hF : F.comp (X+C s) = quintic b := by simp [F,quintic]
  have hL : L.comp (X+C s) = quintic (α*b) := by simp [L,quintic]
  rw [hs,hF,hL] at hw
  exact conflict hb hα hA h.jn (by simpa [natDegree_comp] using hd) h38 h33 hw

end J2.Twenty345.ThirdRow
