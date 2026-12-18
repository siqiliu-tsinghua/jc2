module

public import J2.Twenty345.ThirdRow.Jet
public import J2.GD.Flux.LightOrder
public import J2.GD.Flux.Transport

/-! # The third row vanishes at every stationary simple root -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.ThirdRow
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f F p W L : K[X]}
  {a b z J s α A : K} {P Q R : Plane K} {i j k n : ℕ}
variable [IsAlgClosed K]

theorem slow (hs : Starts P 2) (hp : coeffX P 1 = 0)
    (hj : localJac 10 15 P Q = MvPolynomial.C J*x K^21)
    (hn : J ≠ 0) : Bound (inward 2 1) P (-4) := by
  obtain ⟨a,b,ha,hb,_,hw,ht⟩ := slope hs (by decide) (by decide : 0 < 4)
  by_cases hlt : a*2 < b*4
  · obtain ⟨hco,hwi⟩ := ht hlt
    have hf : Split P P (front P 2 a b) 1 1 2 a b := by
      refine ⟨hwi.ne,homogeneous_face _ _ _,hwi,hs.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    obtain ⟨z,hz⟩ := unit_full hf hs hw (by decide) ha hb hco
      (by omega : a*2 < b*10) (by decide : 4*2 < 10) (F := 15)
      (hj.trans (mul_comm _ _)) (by simpa using hn) hlt (by decide)
    have hb' := hf.integer hb hco (by decide) hz
    obtain ⟨u,hu,he⟩ := full_multiplicity (hf.col_ne hb) (hf.degree hb) hz
    have hi := coeff_second_power (hf.nonzero_center hb hz) (by decide : 0 < 2) hu
    rw [← he] at hi
    obtain ⟨m,hm,h₀⟩ := profile_hit hi
    have hh := hf.shape hm
    have h₁ : a = 1 := by omega
    rw [h₁,hb'] at hh
    have he' : m = idx 1 1 := exp_ext (by rw [idx_left];omega) (by rw [idx_right];omega)
    have hm' := (mem_face_iff.mp hm).1
    rw [he'] at hm'
    have hc : entry P 1 1 ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
    rw [← coeffX_coeff,hp,coeff_zero] at hc
    exact (hc rfl).elim
  exact weaken hw hb (v := 1) (u := 2) (by omega)

open Poles in
theorem simple (h : Input P Q R f J) (hp : coeffX P 1 = 0) (hz : f.rootMultiplicity z = 1) :
    (coeffX P 3).eval z = 0 := by
  have hm : Starts (center z P) 2 := by
    constructor
    · rw [border_center,h.first]
      exact mt (comp_X_add_C_eq_zero_iff (t := z)).mp (pow_ne_zero _ h.monic.ne_zero)
    rw [border_center,← rootMultiplicity_eq_natTrailingDegree,h.first,
      order_pow h.monic.ne_zero,hz]
  have hh := slow hm (by rw [coeffX_center,hp,zero_comp]) (h.toData.centered z) h.jn
  have hv : (coeffX (center z P) 3).coeff 0 = 0 := by
    rw [coeffX_coeff]
    by_contra hn
    have := hh _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at this
    omega
  simpa [coeffX_center,coeff_zero_eq_eval_zero] using hv

end J2.Twenty345.ThirdRow
