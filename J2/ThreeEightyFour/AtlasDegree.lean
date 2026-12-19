module

public import J2.ThreeEightyFour.AtlasUpdated
import J2.Local.Corrections
import J2.Univariate.Orders

/-! # The total degree of the corrected norm is at most twenty -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

def twig (z v : K) := X^2*((X+C z)*(X+C (z-v)))

theorem bud_eq (z v : K) : bud z v = twig z v ^ 2 := by
  simp only [bud,seed,twig,mul_comp,pow_comp,sub_comp,X_comp,C_comp,map_sub]
  ring

theorem twig_ne (z v : K) : twig z v ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (mul_ne_zero (X_add_C_ne_zero _) (X_add_C_ne_zero _))

theorem twig_order (hz : z ≠ 0) (hv : z ≠ v) : (twig z v).rootMultiplicity 0 = 2 := by
  rw [twig,rootMultiplicity_mul (twig_ne _ _),
    rootMultiplicity_eq_zero (p := (X+C z)*(X+C (z-v))) (by
      simp [IsRoot,hz,sub_ne_zero.mpr hv]),add_zero,order_pow X_ne_zero,row_order_zero,
    natTrailingDegree_X,mul_one]

theorem twig_degree (z v : K) : (twig z v).natDegree = 4 := by
  rw [twig,natDegree_mul (pow_ne_zero _ X_ne_zero)
    (mul_ne_zero (X_add_C_ne_zero _) (X_add_C_ne_zero _)),
    natDegree_X_pow,natDegree_mul (X_add_C_ne_zero _) (X_add_C_ne_zero _),
    natDegree_X_add_C,natDegree_X_add_C]

theorem norm_jac (P Q : Plane K) :
    localJac 16 48 P (Q^2-P^3) = 2*(Q*localJac 16 24 P Q) := by
  have hh := localJac_cancel (r := 2) (s := 3) (E := 16) (F := 24) (T := 48)
    (by decide) (by decide) 1 P Q
  norm_num at hh
  exact hh

theorem total_relation (hp : border P = bud z v ^ 2)
    (hn : Layer 0 1 48 N A g) (hj : Bound (inward 0 1) (localJac 16 48 P N) (-33))
    (ha : 20 ≤ A) : RowRel 16 A (twig z v ^ 4) g := by
  rw [bud_eq,← pow_mul] at hp
  have ht := layer_border hp (pow_ne_zero _ (twig_ne z v)) 16
  have hr := ht.top.localRel hn.top hj (by rw [inward_one]; omega)
  rw [faceCol,faceCol,ht.row,hn.row,inward_zero] at hr
  simpa using hr

theorem total_corner (hn : Layer 0 1 48 N A g) (hb : Bound hor N (-38)) :
    A ≤ 10 + (g.rootMultiplicity 0:ℤ) := by
  have ht := profile_bottom (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0)
    (by rw [inward_zero]; decide) hn.top.ne
  obtain ⟨m,hm,he⟩ := ht.realized
  rw [wt_neg,wt_axis,neg_inj] at he
  rw [row_order_zero,← hn.row,← show (m 1:ℤ) = (col _).natTrailingDegree from he]
  obtain ⟨hm,hw⟩ := mem_face_iff.mp hm
  have hl := hb m hm
  rw [wt_inward] at hl hw
  omega

theorem total_bound [CharZero K] (hp : border P = bud z v ^ 2)
    (hz : z ≠ 0) (hv : z ≠ v) (hb : Bound hor N (-38))
    (hj : Bound (inward 0 1) (localJac 16 48 P N) (-33)) :
    Bound (inward 0 1) N (-28) := by
  by_cases hn : N = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨A,g,hg⟩ := layer_exists 0 1 48 hn
  apply hg.top.bound.mono
  by_contra! hl
  have hh := (total_relation hp hg hj (by omega)).orders (by decide)
    (pow_ne_zero _ (twig_ne _ _)) (hg.ne (by decide))
    (by rw [natDegree_pow,twig_degree]; decide) 0
  rw [order_pow (twig_ne _ _),twig_order hz hv] at hh
  have := total_corner hg hb
  omega

theorem norm_bound (he : localJac 16 24 P Q = MvPolynomial.C J*x K^33*R) :
    Bound (inward 0 1) (localJac 16 48 P (Q^2-P^3)) (-33) := by
  rw [norm_jac,he]
  simp only [← map_ofNat (MvPolynomial.C : K →+* Plane K)]
  exact ((bound_horizontal Q).mul ((((bound_x K (inward 0 1)).pow 33).C_mul _).mul
    (bound_horizontal R))).C_mul _

theorem total_line [CharZero K] (hp : border P = bud z v ^ 2)
    (hn : Layer 0 1 48 N 20 g) (hj : Bound (inward 0 1) (localJac 16 48 P N) (-33)) :
    ∃ l : K, l ≠ 0 ∧ g = C l*twig z v^5 := by
  have hr := total_relation hp hn hj le_rfl
  have hs : RowRel 16 20 (twig z v ^ 4) (twig z v ^ 5) := by
    unfold RowRel
    rw [derivative_pow,derivative_pow]
    norm_num [map_ofNat]
    ring
  exact hr.unique hs (by decide) (pow_ne_zero _ (twig_ne _ _)) (hn.ne (by decide))
    (pow_ne_zero _ (twig_ne _ _))

theorem Frame.norm_total [CharZero K] (h : Frame R G S a b c z v w d J)
    (hb : Bound hor (fold a b c z w G ^ 2 - fold a b c z w R ^ 3) (-38)) :
    Bound (inward 0 1) (fold a b c z w G ^ 2 - fold a b c z w R ^ 3) (-28) :=
  total_bound (border_fold h.edge a b c w) h.zn h.diff hb (norm_bound h.folded_jac)

end J2.ThreeEightyFour.Atlas
