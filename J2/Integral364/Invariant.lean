module

public import J2.Integral364.Whole

/-! # The fifth power of the angular residue divided by the source is a unit at nineteen -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

theorem Normal.good [CharZero K] [IsAlgClosed K] [CharP (ResidueField R) 19]
    (h : Normal A B W J) (ha : RedPoly R A F) (hf : F.natDegree = 9) (hm : F.Monic)
    (hb : RedPoly R B G) (hg : G.natDegree = 12) (hn : G.Monic)
    (ha₀ : A.coeff 0 = 0) (hw : Wide 9 12 F G) :
    ∃ s t : ResidueField R, Red R J s ∧ s ≠ 0 ∧ Red R (W.coeff 8) t ∧ t ≠ 0 := by
  let _ := closed_residue R
  obtain ⟨E,he,h₁,hp⟩ := h.energy
  obtain ⟨M,hM⟩ := hp.integral ha hf hb hn.ne_zero h₁
  have hj := ((((RedPoly.ofNat R 3).mul ha).mul hb.deriv).sub
    (((RedPoly.ofNat R 4).mul ha.deriv).mul hb))
  rw [h.source] at hj
  obtain ⟨hs,hθ⟩ := hj.of_const
  generalize (3*F*derivative G-4*derivative F*G).coeff 0 = s at hs hθ
  have hd := ((ha.pow 4).sub (hb.pow 3)).eq (hs.const.mul hM) he
  have hs' : s ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul,sub_eq_zero] at hd
    refine count (hp.reduced ha hb hM) hf hg (hM.degree h₁)
      ((ha.coeff 0).eq (Red.zero _) ha₀) hw hd ?_
    intro z ho hl
    exact two hp h.source h.jn ha hb hM hm.ne_zero hn.ne_zero ho hl
  have ht := reduced_rem ha hb h.ma (h.low.trans_lt (by rw [h.da]; decide)) h.remainder
  refine ⟨_,_,hs,hs',ht.coeff 8,?_⟩
  intro hz
  have hl : (G %ₘ F).natDegree ≤ 7 := by
    have := degree_drop (ht.degree h.low) hz (by decide)
    omega
  apply not_low hf hg hm hn hl (T := G /ₘ F) ?_ (by
      rw [hd]; exact (natDegree_C_mul_le ..).trans (hM.degree h₁)) hs' hθ
  rw [mul_comm,add_comm,modByMonic_add_div]

theorem Normal.invariant [CharZero K] [IsAlgClosed K]
    (h : Normal A B W J) (R : ValuationSubring K) [CharP (ResidueField R) 19] :
    ∃ w : ResidueField R, Red R (W.coeff 8^5/J) w ∧ w ≠ 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root A (by
    rw [degree_eq_natDegree h.ma.ne_zero,h.da]; decide)
  have g := h.translate z
  obtain ⟨d,hd⟩ := wide R (source_wide g.source g.jn (by decide : 0 < 9) (by decide : 0 < 12))
  have t := g.scale hd.nd
  obtain ⟨F,hF,hf,hm⟩ := whole t.da t.ma hd.first
  obtain ⟨G,hG,hg,hn⟩ := whole t.db t.mb hd.second
  have he : (resize 9 d (taylor z A)).coeff 0 = 0 := by
    rw [resize_lo _ hd.nd (by decide),taylor_coeff_zero,hz,zero_mul]
  obtain ⟨s,r,hs,hs',hr,hr'⟩ := t.good hF hf hm hG hg hn he (hd.wide hF hG)
  have hu := (hr.pow 5).mul (hs.inv hs')
  rw [resize_lo _ hd.nd (by decide),high_coeff h.low,show
      (W.coeff 8*d^(12-8))^5*(J*d^20)⁻¹ = W.coeff 8^5/J by
        have := hd.nd
        have := h.jn
        field_simp
        rw [← pow_mul]] at hu
  exact ⟨_,hu,mul_ne_zero (pow_ne_zero _ hr') (inv_ne_zero hs')⟩

end J2.Integral364
