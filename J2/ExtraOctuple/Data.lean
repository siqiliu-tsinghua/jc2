module

public import J2.RationalMinors.Budget
public import J2.Octuple.Eight
public import J2.Path.UniqueCenter
public import J2.Residue.Horizontal
public import J2.Transfer.Infinity

/-! # Normalizing the degree-324 pair with an additional light horizontal root -/

@[expose] public section
noncomputable section
namespace J2.ExtraOctuple
open Polynomial Residue Poles Minors Octuple RationalMinors

variable {K : Type*} [Field K] {P Q H U V R B : Plane K} {f g A : K[X]} {J z w u : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}

abbrev left (P : Plane K) := reindex (dir (-1) 3) 6 1 P
abbrev right (Q : Plane K) := reindex (dir (-1) 3) 9 1 Q

/-- The degree-324 configuration in the original Keller coordinates,
scaled so the distinguished face has monic base. -/
structure Input (P Q : Plane K) (f : K[X]) (J : K) : Prop where
  keller : Keller P Q
  first : Bound (axis 1) P 54
  second : Bound (axis 1) Q 81
  infinity : Bound (dir 1 1) P 216
  infinity' : Bound (dir 1 1) Q 324
  upper : Bound (dir (-1) 3) P 6
  upper' : Bound (dir (-1) 3) Q 9
  top : slice P 54 ≠ 0
  degree : (slice P 54).natDegree = 162
  heavy : (slice P 54).rootMultiplicity 0 = 156
  origin : ∃ c : K, c ≠ 0 ∧ border (atInfinity 216 P) = C c*X^54
  partner : Starts (atInfinity 324 Q) 81
  face : Face 2 3 3 2 27 (left P) (right Q) f J

theorem Input.unit (t : Input P Q f J) : (slice (left P) 54).eval 0 = 1 := by
  rw [slice_border,t.face.first,← show (f^2).natDegree = 54 by
    rw [natDegree_pow,t.face.degree],coeff_natDegree]
  exact (t.face.monic.pow _).leadingCoeff

theorem Input.light (t : Input P Q f J) {z : K} (hz : z ≠ 0) :
    (slice P 54).rootMultiplicity z ≤ 6 := by
  have he := Cover.two_orders t.top hz
  rw [t.degree,t.heavy] at he
  omega

theorem mono {a : K} (h : MonoAt (leading P) i j) (ht : P.totalDegree = n)
    (ha : a ≠ 0) : ∃ c : K, c ≠ 0 ∧ border (atInfinity n (MvPolynomial.C a*P)) = C c*X^j := by
  have hdir : dir 1 1 = ordinary := by funext i; simp [dir,ordinary]
  have hb : border (atInfinity n P) = col (leading P) := by
    rw [atInfinity,hdir,← ht,(ordinary_bound P).border_reindex]
  obtain ⟨c,hc,he⟩ := h
  refine ⟨a*c,mul_ne_zero ha hc,?_⟩
  unfold atInfinity at hb ⊢
  rw [reindex_C_mul,map_mul,border_C,hb,he,
    map_mul,map_mul,map_pow,map_pow,col_C,col_x,col_y,one_pow,one_mul,map_mul,mul_assoc]

theorem input [CharZero K] (h : Routed P Q H z 2 3 81 27 78 27 3 1 3 2 8 ⟨78,3,[]⟩) :
    ∃ a b J : K, a ≠ 0 ∧ b ≠ 0 ∧
      Input (MvPolynomial.C a*P) (MvPolynomial.C b*Q) (GD.unitLeading (col H)) J := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h.toBranch
  have he : J2.mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  obtain ⟨T,ht⟩ := h.centered.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := ht.top_orders
  have hp : Bound (J2.mixed 3 1) P 6 := h.leading_left.bound
  have hq : Bound (J2.mixed 3 1) Q 9 := h.leading_right.bound
  rw [he] at hp hq
  have hl : (slice P 54).rootMultiplicity 0 = 156 := by
    have hu : (row T).rootMultiplicity 0 = 78 := ht.order_zero h.centered
    exact (ho 0).trans (by rw [hu])
  have hne : slice P 54 ≠ 0 := hn
  refine ⟨a,b,J,ha,hb,?_,(ht.minimal.horizontal ht.left).bound.C_mul a,
    (ht.minimal.horizontal_right ht.right).bound.C_mul b,
    (total_bound h.degrees.left).C_mul a,(total_bound h.degrees.right).C_mul b,
    hp.C_mul a,hq.C_mul b,?_,?_,?_,mono ht.left h.degrees.left ha,?_,?_⟩
  · obtain ⟨c,hc,hj⟩ := h.minimal.keller
    exact ⟨a*(b*c),mul_ne_zero ha (mul_ne_zero hb hc),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  · rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hne
  · rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hne,natDegree_C,zero_add]
    exact hd
  · rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hne),
      rootMultiplicity_C,zero_add,hl]
  · obtain ⟨c,hc,he⟩ := mono ht.right h.degrees.right hb
    refine ⟨by rw [he]; exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero),?_⟩
    rw [he,natTrailingDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero),
      natTrailingDegree_C,natTrailingDegree_X_pow,zero_add]
  unfold left right
  rw [reindex_C_mul,reindex_C_mul,← he]
  exact hf

end J2.ExtraOctuple
