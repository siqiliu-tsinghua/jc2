module

public import J2.Cover.Orbit
public import J2.RationalMinors.Profile
public import J2.Path.Witness
public import J2.Local.Improve

/-! # The height-nine column with one simple root and one octuple root -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T G S : Plane K} {z b u v t J a : K}
    {f g p q : K[X]} {i j k l m n d h α β : ℕ} {M : ℕ → K[X]}

structure FullBounds (P Q : Plane K) : Prop where
  unit : MonicY P 63
  lp : Bound (dir 1 4) P 252
  lq : Bound (dir 1 4) Q 396

/-- Horizontal order 24 at the origin and three further units of mass. -/
def SideBounds (P Q : Plane K) (b : K) : Prop :=
  ∃ R S U : Plane K, RationalMinors.Profile R U 63 168 3 21 ∧ Keller R S ∧
    Bound (dir (-1) 3) S 33 ∧ P = center b U ∧ Q = center b (reindex (dir (-1) 3) 33 1 S)

theorem SideBounds.shear (h : SideBounds P Q b) (a : K) :
    SideBounds P (Q-MvPolynomial.C a*(x K^12*P)) b := by
  obtain ⟨R,S,U,hp,hj,hq,rfl,rfl⟩ := h
  have hw : Bound (dir (-1) 3) R 21 := hp.side
  refine ⟨R,S-MvPolynomial.C a*R,U,hp,?_,hq.sub ((hw.C_mul a).mono (by decide)),rfl,?_⟩
  · obtain ⟨t,ht,hk⟩ := hj
    exact ⟨t,ht,by rw [jac_sub_right,jac_C_mul_right,jac_self,mul_zero,sub_zero,hk]⟩
  rw [map_sub,reindex_C_mul,hw.reindex_raise (by decide : (21:ℤ) ≤ 33),map_sub,
    map_mul,map_mul,map_pow,center,subst_C,subst_x,hp.coord]
  rfl

structure Board (P Q : Plane K) (b J : K) : Prop extends Face 7 11 3 2 9 P Q ((X+C b)*X^8) J where
  bn : b ≠ 0
  bounds : FullBounds P Q ∨ SideBounds P Q b
  op : Bound (inward 3 1) (center (-b) P) (-21)
  oq : Bound (inward 3 1) (center (-b) Q) (-33)

theorem center_cancel (b : K) (P : Plane K) : center (-b) (center b P) = P := by
  rw [center,center,subst_subst,subst_x,map_add,subst_y,subst_C,map_neg,
      ← sub_eq_add_neg,sub_add_cancel,subst_id]

theorem Board.shear (h : Board P Q b J) (a : K) :
    Board P (Q-MvPolynomial.C a*(x K^12*P)) b J := by
  have he : Face 7 11 3 2 9 P (Q-MvPolynomial.C a*(x K^12*P)) ((X+C b)*X^8) J := by
    refine { h.toFace with second := ?_, equation := ?_ }
    · simp [h.second, border_x]
    rw [localJac_sub,h.equation,localJac_C_mul,
      show (12:ℕ) = ((↑(11*3:ℕ):ℤ)-↑(7*3:ℕ)).toNat from rfl,
      localJac_pad (by decide),show localJac (↑(7*3:ℕ)) (↑(7*3:ℕ)) P P = 0 by unfold localJac; ring]
    simp
  refine ⟨he,h.bn,?_,h.op,?_⟩
  · rcases h.bounds with u|u
    · exact Or.inl ⟨u.unit,u.lp,u.lq.sub
        ((((bound_x K (dir 1 4)).pow 12).mul u.lp).C_mul a |>.mono (by decide))⟩
    exact Or.inr (u.shear a)
  rw [map_sub,map_mul,map_mul,map_pow,center,subst_C,subst_x]
  exact h.oq.sub ((((bound_x K (inward 3 1)).pow 12).mul h.op).C_mul a)

variable [CharZero K] [IsAlgClosed K]

theorem board (g : Branch P Q H z 33 7 11 24 9 3 1 3 2 8) :
    ∃ U V : Plane K, ∃ b J : K, Board U V b J := by
  obtain ⟨u,v,R,J,h⟩ := Cover.full_coordinates g (γ := 4) rfl rfl
  obtain ⟨b,hb,ho,_⟩ := Cover.orbit g
  have hz : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by
    have := Cover.positive_zero g
    omega
  rw [two_roots h.monic hb h.degree hz (ho b rfl),pow_one] at h
  have hs := h.translate b
  rw [mul_comp,X_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right] at hs
  refine ⟨_,_,_,_,hs.toFace,hb,Or.inl ⟨hs.table.monic,hs.table.first,hs.table.second⟩,?_,?_⟩
  · rw [center_cancel]; exact Cover.original_bound g.leading_left.bound u
  rw [center_cancel]; exact Cover.original_bound g.leading_right.bound v

theorem Board.tie (h : Board P Q b J) : Tie P Q 7 11 8 4 11 := by
  have hz : ((X+C b)*X^8).rootMultiplicity 0 = 8 := by
    rw [rootMultiplicity_mul h.monic.ne_zero,rootMultiplicity_eq_zero (by
      simp [IsRoot,h.bn]),zero_add,order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one]
  have h' := h.at_zero hz (by decide)
  obtain ⟨U,V,path,_,t⟩ := h'.forced (by decide +kernel) (by decide : Nat.Coprime 4 11) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial h' (by decide)
  exact t

end J2.Octuple363
