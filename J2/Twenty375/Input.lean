module

public import J2.CommonRow.Descendants
public import J2.CommonRow.Short
public import J2.IntegralAxis.Lower

/-! # The exterior unit chart, with the lower axis retained -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

variable [CharZero K] [IsAlgClosed K]

structure PlaneData (P Q : Plane K) (f : K[X]) (z J : K) : Prop
    extends Face 2 3 25 4 25 P Q f J where
  zn : z ≠ 0
  small : f.rootMultiplicity 0 = 5
  large : f.rootMultiplicity z = 20
  firstLevel : Bound (dir 1 1) P 50
  secondLevel : Bound (dir 1 1) Q 75
  arc : ∃ w : K[X], w.eval 0 = 0 ∧ Bound (inward 5 1) (translateY w P) (-50) ∧
    Bound (inward 5 1) (translateY w Q) (-75)

structure Fixed (P Q : Plane K) (f : K[X]) (z J a b : K) : Prop
    extends PlaneData P Q f z J where
  correction : ∃ g, CommonRow.First (CommonRow.correction 25 P Q a b) 110 g

private def arc (P Q : Plane K) : Prop :=
  ∃ w : K[X], w.eval 0 = 0 ∧ Bound (inward 5 1) (translateY w P) (-50) ∧
    Bound (inward 5 1) (translateY w Q) (-75)

omit [CharZero K] [IsAlgClosed K] in
private theorem arc_shift (t : K) (hi : 1 < i) (h : arc P Q) :
    arc (subst (x K) (shiftY i t) P) (subst (x K) (shiftY i t) Q) := by
  obtain ⟨w,hw,hp,hq⟩ := h
  have he (R : Plane K) :
      translateY (w-C t*X^i) (subst (x K) (shiftY i t) R) = translateY w R := by
    simp [translateY,subst_subst,shiftY,add_assoc]
  exact ⟨w-C t*X^i,by simp [hw,show i ≠ 0 by omega],by rw [he]; exact hp,by rw [he]; exact hq⟩

theorem input (h : Branch P Q H z 125 2 3 100 25 5 1 25 4 20) :
    ∃ (U V : Plane K) (f : K[X]) (z J : K), PlaneData U V f z J := by
  obtain ⟨a,b,R,j,g⟩ := Cover.full_coordinates h (γ := 6) rfl rfl
  obtain ⟨u,hu,hh,_⟩ := Cover.orbit h
  have hm := hh u rfl
  have ht := Cover.two_orders g.monic.ne_zero hu
  rw [g.degree,hm] at ht
  have ho : (GD.unitLeading (col H)).rootMultiplicity 0 = 5 := by
    have hb := h.col_zero.1
    rw [GD.unit_order h.col_ne] at ht ⊢
    omega
  have hx := IntegralAxis.upper g.toFace (by decide) (by omega) (by omega) (by decide)
  obtain ⟨U,V,ha,hv,_,_,hp,hq⟩ := hx.lower_preserving arc arc_shift
    ⟨0,by simp,by simpa [translateY] using Cover.original_bound h.leading_left.bound a,
      by simpa [translateY] using Cover.original_bound h.leading_right.bound b⟩
    (by decide) g.table.first (w := dir 0 0) (by simp [dir]) (d := 0) (e := 0)
    (by intro t _; simp [wt_dir]) (by intro t _; simp [wt_dir])
  exact ⟨U,V,_,u,j,⟨⟨g.left,g.right,g.coprime,g.dp,g.bound,g.monic,g.degree,g.clock,
    hv.first,hv.second,g.jn,hv.equation⟩,hu,ho,hm,hp,hq,ha⟩⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem add_jac (l m : ℤ) (P Q U : Plane K) :
    localJac l m P (Q+U) = localJac l m P Q + localJac l m P U := by
  simp only [localJac,radial,map_add]
  ring

omit [CharZero K] [IsAlgClosed K] in
private theorem constant_jac (n : ℕ) (l : ℤ) (a : K) (P : Plane K) :
    localJac l n P (MvPolynomial.C a*x K^n) = 0 := by
  have hz : radial n (x K^n) = 0 := by
    rw [radial,Int.cast_natCast,scaled_diff_pow,MvPolynomial.pderiv_X_self,mul_one,sub_self]
  rw [localJac_C_mul,localJac,hz]
  simp [x]

omit [CharZero K] [IsAlgClosed K] in
private theorem adjusted_jac (i j t : K) :
    localJac 50 75 (P+MvPolynomial.C t*x K^50)
      (Q+MvPolynomial.C i*x K^25*P+MvPolynomial.C j*x K^75) =
        localJac 50 75 P Q := by
  have hs (U V : Plane K) (l m : ℤ) : localJac m l U V = -localJac l m V U := by
    unfold localJac; ring
  have hz : localJac 50 75 P (x K^25*P) = 0 := by
    rw [show 25 = ((75:ℤ)-50).toNat by rfl,localJac_pad (by decide)]
    unfold localJac; ring
  have h₁ (U : Plane K) : localJac 75 50 U (MvPolynomial.C t*x K^50) = 0 :=
    constant_jac 50 75 t U
  have h₂ : localJac 50 75 P (MvPolynomial.C j*x K^75) = 0 := constant_jac 75 50 j P
  rw [hs,add_jac,h₁,add_zero,hs,neg_neg,add_jac,h₂,add_zero,add_jac,
    mul_assoc,localJac_C_mul,hz,mul_zero,add_zero]

omit [CharZero K] [IsAlgClosed K] in
private theorem adjusted_bounds (w : Weight) (d e : ℤ) (i j t : K) (hp : Bound w P d)
    (hq : Bound w Q e) (hd : 50*w 0 = d) (he : 75*w 0 = e) :
    Bound w (P+MvPolynomial.C t*x K^50) d ∧
    Bound w (Q+MvPolynomial.C i*x K^25*P+MvPolynomial.C j*x K^75) e := by
  refine ⟨hp.add ((((bound_x K w).pow 50).C_mul t).mono (by omega)),
    (hq.add (((((bound_x K w).pow 25).C_mul i).mul hp).mono (by omega))).add
      ((((bound_x K w).pow 75).C_mul j).mono (by omega))⟩

private theorem selected :
    CommonRow.candidates 2 2 3 25 4 [5,20] = [110] := by decide +kernel

theorem PlaneData.fix (h : PlaneData P Q f z J) :
    ∃ (U V : Plane K) (a b : K), Fixed U V f z J a b := by
  obtain ⟨l,hl⟩ := CommonRow.index h.toFace (z := 0) (by rw [h.small]; decide)
    (by rw [h.small]; decide)
  have hm := hl.mem h.toFace (l := [5,20]) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro k (rfl | rfl)
    · exact ⟨0,h.small⟩
    exact ⟨z,h.large⟩) 2
  rw [selected,List.mem_singleton] at hm
  subst l
  obtain ⟨F,g,hF,hg,_⟩ := hl.witness
  obtain ⟨i,j,t,a,b,he⟩ := hF.weierstrass 25 P Q
  rw [he] at hg
  obtain ⟨hp,hq⟩ := adjusted_bounds _ _ _ i j t h.firstLevel h.secondLevel rfl rfl
  refine ⟨_,_,a,b,⟨⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    ?_,?_,h.jn,?_⟩,h.zn,h.small,h.large,hp,hq,?_⟩,g,hg⟩⟩
  · simp [h.first]
  · simp [h.second]
  · exact (adjusted_jac _ _ _).trans h.equation
  obtain ⟨w,hw,h₁,h₂⟩ := h.arc
  refine ⟨w,hw,?_⟩
  simpa only [translateY,map_add,map_mul,map_pow,subst_C,subst_x] using
    adjusted_bounds _ _ _ i j t h₁ h₂ rfl rfl

end J2.Twenty375
