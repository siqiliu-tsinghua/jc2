module

public import J2.ThreeEightyNine.Jet.Circle

/-! # Turning the homogeneous equations into the certified normalized system -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c x y z u v w q t d e r s m : K} {L W : K[X]}

theorem to_reading {δ h : K} (hn : δ ≠ 0)
    (he : cubVal a b c x L = δ^12) (hs : eqSlope a b c x y z u L = 0)
    (hd : grad a b c*x = δ*d) (hh : tang a b c x y z = h) :
    Reading a b c δ d (h+u) L := by
  unfold cubVal at he
  unfold grad at hd
  unfold eqSlope at hs
  rw [hh] at hs
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    rw [hd] at he
    linear_combination he
  unfold grad curv
  linear_combination (a-b)*(a-c)*hs -
    (4*((a-b)+(a-c))*L.eval a+3*((a-b)*(a-c))*(derivative L).eval a)*hd

theorem normalized (hd : disc t ≠ 0)
    (p : Packet 0 (middle t) (last t) (arm t) (leg t) (-(m*den t)) u v w L)
    (he : cubVal 0 (middle t) (last t) (arm t) L = disc t^12) :
    Mixed m t u v w ∧ Reads m t u v w L := by
  have h : arm t+leg t+-(m*den t) = lead m t := by unfold lead; ring
  have hu := p.uv
  have hv := p.uw
  have hw := p.vw
  rw [h] at hu hv hw
  refine ⟨⟨hu,hv,hw⟩,to_reading hd he p.atA ?_ ?_,
    to_reading hd (p.left.trans he) p.atB ?_ ?_,
    to_reading hd (p.right.trans he) p.atC ?_ ?_⟩
  · unfold grad middle last disc; ring
  · unfold tang slope lead; ring
  · unfold grad middle last disc den arm leg; ring
  · unfold tang slope lead; ring
  · unfold grad middle last disc den arm leg; ring
  · unfold tang slope lead; ring

structure Source (a b c x y z u v w : K) (L W : K[X]) (q : K) : Prop where
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  hx : x ≠ 0
  hy : y ≠ 0
  hz : z ≠ 0
  nq : q ≠ 0
  nine : L.natDegree ≤ 9
  ten : W.natDegree ≤ 10
  clock : clockOp (cubic a b c) L W = C q
  packet : Packet a b c x y z u v w L

theorem Source.first (h : Source a b c x y z u v w L W q) : cubVal a b c x L ≠ 0 := by
  have hl : L.eval a ≠ 0 := by
    intro hi
    have hh := congrArg (Polynomial.eval a) h.clock
    simp [clockOp,cubic,hi,h.nq.symm] at hh
  exact mul_ne_zero hl (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.ab)
    (sub_ne_zero.mpr h.ca.symm)) h.hx))

theorem Source.to_input [CharP K 1789] (h : Source a b c x y z u v w L W q)
    (hm : m ≠ 0) (hk : sqVal c a b z+m^2*sqVal a b c x = 0) :
    ∃ t u v w L W, Input m t u v w L W := by
  obtain ⟨t,d,r,s,hd,hr,hx,hy,hz,ha,hb,hc⟩ :=
    coordinates h.ab h.bc h.ca h.hx h.hy h.hz hm h.packet.pair hk
  have hn : d ≠ 0 := by
    intro hj
    rw [hj,zero_mul] at hx
    exact (legs hd).2.1 hx.symm
  let e := disc t^12/((r^2*d)^3*cubVal a b c x L)
  have h0 := mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 2 hr) hn)) h.first
  have he : e ≠ 0 := div_ne_zero (pow_ne_zero 12 hd) h0
  let j := 13*disc t^15/(r^2*e*q)
  have hl := move_comp hr s e L
  have hp := h.packet.affine hl d
  have hm' := cubVal_aff hl a b c x d
  rw [mul_assoc,show e*((r^2*d)^3*cubVal a b c x L) = disc t^12 from div_mul_cancel₀ _ h0] at hm'
  rw [ha,hb,hc,hx,hy,hz] at hp
  rw [ha,hb,hc,hx] at hm'
  obtain ⟨h₁,h₂⟩ := normalized hd hp hm'
  refine ⟨_,_,_,_,_,move r s j W,hd,h₁,h₂,(move_degree ..).trans h.nine,
    (move_degree ..).trans h.ten,?_⟩
  have hw := move_clock hr s e j h.clock
  rw [ha,hb,hc,show r^2*e*j*q = 13*disc t^15 by
    rw [mul_right_comm,show r^2*e*q*j = 13*disc t^15 from
      mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr) he) h.nq)]] at hw
  exact hw

end J2.ThreeEightyNine.Jet
