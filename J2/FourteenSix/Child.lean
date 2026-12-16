module

public import J2.FourteenSix.Gap
public import J2.Cluster.Forced
public import J2.Residue.Descend
public import J2.Poles.SingleMoment
public import J2.Poles.NestedSplit
public import J2.Residue.FirstIndex

/-! # The zero child on the sixfold cover -/

@[expose] public section
noncomputable section
namespace J2.FourteenSix
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V G : Plane K} {f g l A B W : K[X]} {u v z J : K} {i j k N m n : ℕ}

omit [IsAlgClosed K] in
private theorem fixed {t : ℤ} (h : Chart P Q 2 5 22 11 8) (hp : Grid P 1 6 t)
    (path : Shifts 2 5 11 8 P Q U V) : U = P ∧ V = Q := by
  induction path with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t _ s hz ih =>
    obtain ⟨rfl,rfl⟩ := ih
    have hg := hp.pure s hz h.rp h.kp h.first.mem
    obtain ⟨d,e,u⟩ := h.cut t
    have hh := u.weight
    have := u.dp
    omega

/-- The order-eight child retains the grid of the sixfold change of parameter.
It excludes both possible integral translations. -/
theorem angle {t u : ℤ} (h : Face 2 5 22 11 14 P Q f J) (hz : f.rootMultiplicity 0 = 8)
    (hp : Grid P 1 6 t) (hq : Grid Q 1 6 u) : Tie P Q 2 5 8 13 5 := by
  have g := h.at_zero hz (by decide)
  obtain ⟨_,_,path,_,tie⟩ := g.forced_grid g.parent_index hp hq (by decide +kernel)
    (by decide : Nat.Coprime 13 5) rfl
  obtain ⟨rfl,rfl⟩ := fixed g hp path
  exact tie

omit [IsAlgClosed K] in
theorem signal (h : Face 2 5 22 11 14 P Q f J) (hz : f.rootMultiplicity 0 = 8)
    (t : Tie P Q 2 5 8 13 5) (hv : Value (P^2) (y K*Q) 32 256 26 0) : False := by
  have g := h.at_zero hz (by decide)
  obtain ⟨L,he,_⟩ := order_factor h.monic.ne_zero 0
  rw [hz] at he
  have he' := t.endForm (P := P) (Q := Q) (z := 0) g (by simp [center]; exact .refl)
    h.first h.second (h.centered 0) he (d := 6) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hdiv⟩ := hv.weighted_power_leading (p := 2) (m := 16) (by decide)
    t.ap t.bp t.first t.second (MomentLead.y K _ _) rfl (by decide) he'.da
  exact obstruction he' (by norm_num [h.jn]) hd (hr.trans (zero_mul _))
    (by simpa only [pow_one] using hdiv)

theorem selected (h : Face 2 5 22 11 14 P Q f J) (hz : f.rootMultiplicity 0 = 8)
    (hs : ∀ a : K, a ≠ 0 → f.rootMultiplicity a ≤ 1)
    (hi : i ≤ 27) (hv : AtIndex (P^2) (G*Q) 56 256 i v) :
    Value (P^2) (G*Q) 32 256 i v := by
  obtain ⟨B,R,g,rfl⟩ := hv
  have hb := g.border_of_degree (by decide) (f := f^4) (c := 1) (h.monic.pow 4)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,map_pow,h.first,← pow_mul])
  have ho (a : K) : (border B).rootMultiplicity a = 4*f.rootMultiplicity a := by
    rw [hb,order_pow h.monic.ne_zero]
  have he := g.select_rational (k := 32) (z := 0) (i := i) (by rw [ho,hz])
    (by decide) (by decide) (E := 88) (by omega) ((h.source.multiple G).denominator (by decide : 0 < 2))
    (by
      intro a ha hh
      rw [ho] at hh ⊢
      have := hs a ha
      rw [show f.rootMultiplicity a = 1 by omega]
      constructor <;> omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using he

end J2.FourteenSix
