module

public import J2.ThreeEightyFour.AtlasFrame
import J2.Local.Corrections
import J2.Univariate.Orders

/-! # Horizontal descent for the quadratic-cubic norm -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

abbrev hor := inward 1 1

structure Guide (P : Plane K) (f : K[X]) (d : K) : Prop where
  lead : Layer 1 1 16 P 8 f
  size : f.natDegree = 8
  point : f.rootMultiplicity d = 2

theorem RayData.guide (h : RayData P 2 d) (hd : d ≠ 0) : ∃ f, Guide P f d := by
  obtain ⟨a,ha,ht⟩ := h.head
  classical
  change face hor (-8) P = _ at ht
  let g := X^3*(X-C d)
  have hn := mul_ne_zero (pow_ne_zero 3 (X_ne_zero (R := K))) (X_sub_C_ne_zero d)
  have he : col (face hor (-8) P) = C a*g^2 := by
    rw [ht,map_mul,col_C,map_pow,tripleLine,map_mul,map_pow,map_sub,map_mul,
      col_C,col_y,col_x,mul_one]
  have hm : C a*g^2 ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hn)
  refine ⟨_,⟨⟨h.along,?_⟩,he⟩,?_,?_⟩
  · exact fun h₀ => hm (by rw [← he,show face hor (-8) P = 0 from h₀,map_zero])
  · rw [natDegree_C_mul ha,natDegree_pow,natDegree_mul (pow_ne_zero 3 X_ne_zero)
      (X_sub_C_ne_zero d),natDegree_X_pow,natDegree_X_sub_C]
  · rw [rootMultiplicity_mul hm,rootMultiplicity_C,zero_add,order_pow hn,
      rootMultiplicity_mul hn,rootMultiplicity_eq_zero (by simp [hd]),zero_add,
      rootMultiplicity_X_sub_C,ite_eq_left rfl]

variable [CharZero K]

omit [CharZero K] in
theorem Guide.related (h : Guide P f d) (hn : Layer 1 1 48 N A g)
    (hj : Bound hor (localJac 16 48 P N) (-45)) (ha : 10 < A) :
    RowRel 8 A f g := by
  have hr := h.lead.top.localRel hn.top hj (by rw [inward_one]; omega)
  rw [faceCol,faceCol,h.lead.row,hn.row,inward_zero] at hr
  simpa using hr

theorem Guide.raise (h : Guide P f d) (hn : Bound hor N (A-48-1))
    (hj : Bound hor (localJac 16 48 P N) (-45))
    (ha : 4 ∣ A) (hb : 10 ≤ B) (hl : A ≤ B+4) : Bound hor N (B-48) := by
  by_cases hz : N = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨a,g,hg⟩ := layer_exists 1 1 48 hz
  have he := hg.top.le hn
  apply hg.top.bound.mono
  by_contra! ht
  have hr := h.related hg hj (by omega)
  have ho := hr.orders (by decide) (h.lead.ne (by decide)) (hg.ne (by decide))
    (by rw [h.size]; decide) d
  rw [h.point] at ho
  omega

theorem Guide.matching (h : Guide P f d) (hn : Bound hor N (A-48))
    (hj : Bound hor (localJac 16 48 P N) (-45)) (ha : 10 < A)
    (hm : Layer 1 1 48 R A g) (he : RowRel 8 A f g) :
    ∃ c : K, Bound hor (N-MvPolynomial.C c*R) (A-48-1) := by
  by_cases hz : face hor (A-48) N = 0
  · exact ⟨0,by rw [map_zero,zero_mul,sub_zero]; exact hn.drop hz⟩
  have ht : Layer 1 1 48 N A (faceCol hor (A-48) N) := ⟨⟨hn,hz⟩,rfl⟩
  obtain ⟨c,hc,hu⟩ := (h.related ht hj ha).unique he (by decide) (h.lead.ne (by decide))
    (ht.ne (by decide)) (hm.ne (by decide))
  rw [hu] at ht
  exact ⟨c,ht.drop (hm.C_mul hc) (by decide)⟩

omit [CharZero K] in
theorem RayData.companion (h : RayData Q 3 d) : ∃ g, Layer 1 1 24 Q 12 g := by
  obtain ⟨a,ha,ht⟩ := h.head
  have hn : tripleLine d ≠ 0 := by
    intro he
    have hh := congrArg border he
    simp [tripleLine] at hh
  exact ⟨_,⟨h.along,ht.trans_ne
    (mul_ne_zero (MvPolynomial.C_ne_zero.mpr ha) (pow_ne_zero _ hn))⟩,rfl⟩

theorem Guide.start (h : Guide P f d) (hn : Bound hor N (-24))
    (hj : Bound hor (localJac 16 48 P N) (-45)) (hb : border N = 0) :
    Bound hor N (-28) := by
  apply h.raise (A := 24) (B := 20) _ hj (by decide) (by decide) (by decide)
  apply hn.drop
  by_contra he
  have ht : Layer 1 1 48 N 24 (faceCol hor (-24) N) := ⟨⟨hn,he⟩,rfl⟩
  have hd := (h.related ht hj (by decide)).degrees (by decide) (h.lead.ne (by decide))
    (ht.ne (by decide)) (by rw [h.size]; decide)
  rw [h.size] at hd
  obtain ⟨i,hi,hw,hy⟩ := ht.top.faceCol_term (by decide)
  change i 1 = (faceCol hor (-24) N).natDegree at hy
  rw [wt_inward] at hw
  have hx : i 0 = 0 := by omega
  have hc := congrArg (fun p : K[X] => p.coeff (i 1)) hb
  simp only [border_coeff,coeff_zero] at hc
  rw [← hx,idx_eta] at hc
  exact MvPolynomial.mem_support_iff.mp hi hc

end J2.ThreeEightyFour.Atlas
