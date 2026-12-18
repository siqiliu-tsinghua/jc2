module

public import J2.Twenty375.Bridge
public import J2.Twenty375.Angular.Retrieve
public import J2.Twenty375.Mother.Conflict
public import J2.Good.Valuation

/-! # Incompatibility of the parent clock and its two ninefold children

The exterior correction and the contact estimates in `Bridge` reduce the question
to two degree-nine corners. Their sixth coefficients give an invariant
`(v/u)^11 / (J/u^5/22)^3`. Reduction at 53 fixes each invariant under the
thirteenth Frobenius.

In coordinates with the two heavy positions at one and zero, `ratio p q` is
the product of the two light-position ratios. The parent clock gives a
degree-twenty equation for that product. It also gives a linear relation
determining the sum of the two ratios. The negative quotient of the two
invariants must then be either the fifteenth power of the product or a root
of a quadratic determined by the sum and product. The residue calculation
in `Mother.Conflict` excludes every such fixed point.
-/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H : Plane K}
    {p q J m₁ m₂ v₁ v₂ r z : K}

open Check Good IsLocalRing Angular Mother

private theorem placement (h : CoupledNines.Points (1:K) p q) :
    p*q ≠ 0 ∧ edge p ≠ 0 ∧ edge q ≠ 0 ∧
    -(p+q) = (p*q)*ratio p q-p*q-1 ∧
    edge p+edge q = ratio p q+1-(p*q)⁻¹ := by
  have hp := h.left
  have hq := h.right
  refine ⟨mul_ne_zero hp hq,div_ne_zero (sub_ne_zero.mpr h.bp.symm) hp,
    div_ne_zero (sub_ne_zero.mpr h.bq.symm) hq,?_,?_⟩ <;>
    unfold ratio edge <;> field_simp <;> ring

variable [CharZero K]

private theorem comparison (hm : m₁ ≠ 0) (hn : m₂ ≠ 0) (hv : v₂ ≠ 0)
    (hj : J ≠ 0) (hd : m₁ = -r*m₂) :
    -(invariant m₁ J v₁/invariant m₂ J v₂) =
      r^15*((v₁/m₁)/(v₂/m₂))^11 := by
  have hr : r ≠ 0 := fun e => hm (by rw [hd,e,neg_zero,zero_mul])
  unfold invariant
  rw [hd]
  field_simp

private theorem parent (h : Bridge p q J m₁ m₂ v₁ v₂) :
    Horner.val (ratio p q) constraint = 0 ∧
    (Horner.val (ratio p q) offset ≠ 0 →
      allow (ratio p q) (-(invariant m₁ J v₁/invariant m₂ J v₂))) := by
  obtain ⟨F,S,hf,hd,hc,ho⟩ := h.face
  obtain ⟨hn,hp,hq,he,hs⟩ := placement ho.toPoints
  obtain ⟨M,hm,hh⟩ := equations ho hf hd hc
  obtain ⟨ha,hb⟩ := lower hm hh
  obtain ⟨_,hu,hv⟩ := prepare hn he ha hb
  obtain ⟨hr,hl⟩ := consequence hu hv
  refine ⟨hr,fun ht => ?_⟩
  rw [comparison h.first.1 h.second.1 h.second.2.1 h.jn h.distance]
  have hw := hs.trans (slope_eq hl hn ht).symm
  rcases h.choice with he|he|he
  · exact .inl (by rw [he,one_pow,mul_one])
  · rw [he]
    exact off hp hq rfl hw
  rw [he]
  exact off hq hp (mul_comm _ _) ((add_comm _ _).trans hw)

private theorem leading (L : Type*) [Field L] [CharP L 53] :
    Horner.val (0:L) constraint.reverse ≠ 0 := by
  have he : Horner.val (0:L) constraint.reverse = 2704 := by
    change ((2704:ℤ):L)+0*_ = _
    norm_num
  rw [he,← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff L 53]
  decide

variable [IsAlgClosed K]

private theorem close (h : Bridge p q J m₁ m₂ v₁ v₂) : False := by
  obtain ⟨O,hO⟩ := over_prime K (by decide : Nat.Prime 53)
  obtain ⟨he,hh⟩ := parent h
  obtain ⟨r,hr,hm⟩ := Horner.reduce_root (A := O) he (leading _)
  obtain ⟨ht,hw⟩ := units hm
  obtain ⟨u,hu,_,hf⟩ := retrieve h.first O
  obtain ⟨v,hv,hn,hg⟩ := retrieve h.second O
  apply refuse hm (z := -(u/v))
  · change iterateFrobenius (ResidueField O) 53 13 (-(u/v)) = _
    rw [map_neg,map_div₀,hf,hg]
  exact reduce_allow hr ht hw (red_div hu hv hn).neg (hh ((Horner.red hr offset).ne hw))

theorem exclude (g : Routed P Q H z 2 3 100 25 100 25 5 1 25 4 20 ⟨100,25,[]⟩) : False :=
  main (fun h => close h) g.toBranch

end J2.Twenty375
