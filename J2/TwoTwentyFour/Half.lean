module

public import J2.TwoTwentyFour.FourZero
public import J2.TwoTwentyFour.Six
public import J2.Residue.RationalZero

/-! # Passing two moments to the fourfold origin at slope one half -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour
open MvPolynomial Residue Cluster

namespace Third

variable {K : Type*} [Field K] {P Q : Plane K}

/-- The linear multiplier loses one parameter power at the first split. -/
theorem at_half (a : K) (t : Tie P Q 2 7 6 1 2)
    (hv : Value (P^2) (weight a*Q) 24 320 27 0) :
    AtIndex ((focus 1 2 12 P)^2) (weight a*focus 1 2 42 Q) 24 240 34 0 := by
  have hc : Carry (center 0 (P^2)) (center 0 Q) (P^2) Q 0 0 := by
    intro G m n i v _ h
    simpa [center] using h
  have hw : Value (center 0 (P^2)) (center 0 (weight a*Q)) 24 320 27 0 := by
    simpa [center] using hv
  have he : test 1 2 0 0 (zoom 1 2 0) (weight a) = x K^1*weight a := by
    simp only [test,weight,map_sub,map_zero,map_mul,subst_y,subst_x,subst_C]
    ring
  obtain ⟨B,R,hr,h₀⟩ := hc.descend hw (by decide) t.ap t.bp (t.first.inward_power 2)
    t.second he (j := 34) (L := 240) rfl (by decide)
  have he' : reindex (inward ↑(1:ℕ) ↑(2:ℕ)) (-(↑(1:ℕ)*↑(24:ℕ))) 1 (P^2) =
      (focus 1 2 12 P)^2 := t.first.reindex_pow 1 2
  rw [he'] at hr
  exact ⟨B,R,hr,h₀⟩

variable [CharZero K] [IsAlgClosed K]

theorem reduction (h : Chart P Q 2 7 8 3 6) (hn : Parent P 2 8 2) :
    (Value P Q 12 320 41 0 → False) ∧
    ((∀ a : K, Value (P^2) (weight a*Q) 24 320 27 0) → False) := by
  obtain ⟨H,L,t,u,g,h₀,_,_⟩ := unique_split h hn (by decide)
    (show live 2 7 8 3 2 0 1 6 = [⟨1,2,10,5,4,[1]⟩] by decide +kernel) (by decide)
  have hc : Chart (focus 1 2 12 P) (focus 1 2 42 Q) 2 7 10 5 4 := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      h.child t u g 0 h₀ (by decide)
  have hg : Grid (focus 1 2 12 P) 1 2 (-12) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      (grid_one P).zero_child t.first
  obtain ⟨hf,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hs := h.focus_source t u
  constructor
  · intro hv
    obtain ⟨B,R,hr,he⟩ := hv.next (by decide) t.ap t.bp t.first t.second
      (j := 51) (M := 240) rfl (by decide)
    have hb := hr.border_of_degree (by decide) (hf.pow 2)
      (by rw [Polynomial.natDegree_pow,hd]) ha hp
    have hz : (border B).rootMultiplicity 0 = 8 := by
      rw [hb,order_pow hf.ne_zero,GD.unit_order (g.col_ne t.bp),h₀]
    have hj : RationalSource (focus 1 2 12 P) (focus 1 2 42 Q) 20 70 5 := by
      simpa only [pow_one,one_mul] using! hs.single.denominator (by decide : 0 < 1)
    have hx := hr.rational_zero hz (by decide) (by decide) (by decide : 51+2*20 < 240)
      hj (by decide) (by decide)
    exact ordinary hc (he ▸ hx)
  intro hv
  apply weighted hc hg
  intro a
  obtain ⟨B,R,hr,he⟩ := at_half a t (hv a)
  have hp' : border ((focus 1 2 12 P)^2) =
      Polynomial.C (α^2)*(GD.unitLeading (col H))^4 := by
    rw [map_pow,hp,mul_pow,← map_pow,← pow_mul]
  have hb := hr.border_of_degree (by decide) (hf.pow 4)
    (by rw [Polynomial.natDegree_pow,hd]) (pow_ne_zero _ ha) hp'
  have hz : (border B).rootMultiplicity 0 = 16 := by
    rw [hb,order_pow hf.ne_zero,GD.unit_order (g.col_ne t.bp),h₀]
  have hx := hr.rational_zero hz (by decide) (by decide) (by decide : 34+2*40 < 240)
    ((hs.multiple (weight a)).denominator (by decide : 0 < 2)) (by decide) (by decide)
  exact he ▸ hx

end Third

end J2.TwoTwentyFour
