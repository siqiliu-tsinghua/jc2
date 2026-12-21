module

public import J2.Pair400.Shear
public import J2.TwoTwenty.Input
public import J2.Path.Column
public import J2.Path.UniqueCenter

/-! # 第十六条路径的九重中心与外侧最高项 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

variable [CharZero K] [IsAlgClosed K]

abbrev Route16 (P Q H : Plane K) (z : K) :=
  Routed P Q H z 3 4 90 10 45 10 5 1 5 4 9 ⟨45,5,[]⟩

structure EndAt (P U : Plane K) (r : ℕ) (z : K) : Prop where
  lift : Raised X (5*r) P U
  edge : ∃ a : K, a ≠ 0 ∧ border U = C a*(X*(X-C z)^9)^r
  low : Bound (inward 1 2) (center z U) (-((9:ℤ)*r))

structure Site (P Q U V : Plane K) (z : K) : Prop where
  nz : z ≠ 0
  first : EndAt P U 3 z
  second : EndAt Q V 4 z
  outside : ∃ J, Outward U V J
  tall : Tall U 15 4 (border U)
  right : border V ≠ 0
  degree : Bound (dir 1 6) U 315

omit [CharZero K] [IsAlgClosed K] in
theorem end_border {α : K} (h : Bound (mixed 5 1) P n)
    (he : face (mixed 5 1) n P = MvPolynomial.C a*H^r)
    (hf : col H = C α*(X*(X-C z)^9)) (ha : a ≠ 0) (hα : α ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ border (reindex (mixed 5 1) n 1 P) = C c*(X*(X-C z)^9)^r := by
  refine ⟨a*α^r,mul_ne_zero ha (pow_ne_zero _ hα),?_⟩
  rw [h.border_reindex,he]
  change col _ = _
  rw [map_mul,map_pow,col_C,hf,mul_pow,map_mul,map_pow,mul_assoc]

omit [CharZero K] [IsAlgClosed K] in
theorem high_point (h : Raised X 15 P U) (hm : MonoAt (leading P) 270 30) :
    idx 135 30 ∈ U.support := by
  have hh : (slice P 30).coeff 270 ≠ 0 := by
    rw [slice_coeff]
    exact MvPolynomial.mem_support_iff.mp (mem_face_iff.mp hm.mem).1
  have he := congrArg (fun f : K[X] => f.coeff 285) (h.slices 30)
  simp only [← pow_mul,coeff_X_pow_mul',show 5*30 ≤ 285 by decide,show 15 ≤ 285 by decide,
    ite_true] at he
  apply MvPolynomial.mem_support_iff.mpr
  change entry U 135 30 ≠ 0
  rw [← slice_coeff]
  exact ne_of_eq_of_ne he hh

theorem site (h : Route16 P Q H z) : ∃ U V, Site P Q U V (z^5) := by
  have g := h.toBranch
  have hp : Bound (mixed 5 1) P (↑(15:ℕ)) := g.leading_left.bound
  have hq : Bound (mixed 5 1) Q (↑(20:ℕ)) := g.leading_right.bound
  have hz := pow_ne_zero 5 g.root_ne
  obtain ⟨a,b,ha,hb,he,hf⟩ := g.powers
  obtain ⟨c,hc,hc'⟩ := g.col_shape rfl
  have hu := Raised.column hp
  have hv := Raised.column hq
  have hm : Sieve.children 3 4 5 4 9 (Sieve.survives 3 4 9) = false := by decide +kernel
  obtain ⟨A,B,path,_,t⟩ := g.col_chart.forced (a := 1) (b := 2) hm (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := hp.column_base g.col_ne g.col_degree g.col_order ha he
  refine ⟨_,_,hz,⟨hu,end_border hp he hc' ha hc,t.first⟩,
    ⟨hv,end_border hq hf hc' hb hc,t.second⟩,?_,?_,
    (hq.column_base g.col_ne g.col_degree g.col_order hb hf).1,?_⟩
  · obtain ⟨J,hJ,hj⟩ := g.minimal.keller
    refine ⟨_,high_point hu h.centered.left,
      reindex_y _ (g.minimal.horizontal h.centered.left).bound,column_source hp hq hj,?_⟩
    simpa using hJ
  · change Tall (columnAt 5 15 P) 15 4 (border (columnAt 5 15 P))
    refine ⟨by decide,by decide,layer_border rfl h₁ _,?_,?_⟩
    · exact not_full_of_order h₁ (z := z^5) (by rw [h₃]; decide) (by rw [h₃,h₂]; decide)
    rw [h₂]
    decide
  have := hp.column
  rw [g.degrees.left] at this
  exact this

end J2.Pair400
