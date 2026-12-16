module

public import J2.ThreeNineteen.Sites
public import J2.PairColumns.Only

/-! # Horizontal multiplicities away from a distinguished root -/

@[expose] public section
noncomputable section
namespace J2.LightRows
open Polynomial Residue Poles PairColumns

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V T R : Plane K} {A : K[X]} {t : K}
    {r s a b m d p n w u v e j l k i N lo hi : ℕ}

open Sieve

/-- Read the actual horizontal multiplicities from the same table that was
used to find the route. The row can have arbitrarily many light places. -/
theorem light (h : Horizontal P Q T r s a b) (hc : Centered P Q r s a b m)
    (hm : b < m) (hl : lo ≤ s*(a+b)) (hh : s*(a+b) ≤ hi)
    (hs : (afterNine lo hi).all (fun x => !(decide (x.candidate.g = a+b ∧
        x.candidate.shape.r = r ∧ x.candidate.shape.s = s ∧ x.height = b ∧
        x.route.endpoint = m)) || x.horizontal.all (fun i => decide (i+m ≤ a → i = d))) = true) :
    ∀ t : K, t ≠ 0 → 0 < (row T).rootMultiplicity t → (row T).rootMultiplicity t = d := by
  have he := h.order_zero hc
  obtain ⟨_,_,M,B,U,W,D,c,q,path,g,hp,hu⟩ := h.routed (by rwa [he] : b < (row T).rootMultiplicity 0) hl hh
  have hi' : track r s a b M B U W D c q path (Opposite.masses (row T)) ∈ afterNine lo hi := by
    refine List.mem_filter.mpr ⟨g.remaining_mem hu,?_⟩
    simp only [Track.nine,track,Nat.add_sub_cancel,Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (nine_excludes g.centered.toNormal)
  have hh' := List.all_eq_true.mp hs _ hi'
  simp only [track,hp,he] at hh'
  intro t ht hn
  have hx := Cover.two_orders h.ne ht
  rw [he,h.degree] at hx
  exact of_decide_eq_true (List.all_eq_true.mp hh' _
    ((Opposite.masses_mem _).mpr ⟨t,(GD.root_mem h.ne).mpr hn,rfl⟩)) hx

theorem side_cost (h : Horizontal P Q T r s a b) (hz : Below P Q (r*b) j)
    (g : Fraction P (y K^j*Q) (r*b) A R) (ht : A*slice P (r*b) ≠ 0)
    (hn : slice R (r*b-1) ≠ 0) (hs : (row T).rootMultiplicity t = d)
    (hd : d < b) (hp : (j+1)*d < (p+1)*b) :
    (A*slice P (r*b)).rootMultiplicity t ≤ (slice R (r*b-1)).rootMultiplicity t+p := by
  have ho := (h.top_orders.2.2 t).trans (congrArg (r*·) hs)
  have hh := MomentOrder.finite g hz (h.minimal.horizontal h.left).bound
    (h.translate t).minimal.keller ht hn (ho.trans_lt (Nat.mul_lt_mul_of_pos_left hd h.data.left_pos))
  rw [ho,mul_left_comm _ r,mul_left_comm _ r,mul_left_comm _ r d,← mul_add] at hh
  have hu := Nat.le_of_mul_le_mul_left hh h.data.left_pos
  by_contra! he
  have hx := Nat.mul_le_mul_right b (show
    (slice R (r*b-1)).rootMultiplicity t+(p+1) ≤ (A*slice P (r*b)).rootMultiplicity t by omega)
  rw [add_mul] at hx
  omega

/-- Compare the loss at the main place and all light places with the
degree saved at infinity. Raising to d avoids any choice of a d-th root
of the horizontal row. -/
theorem vanish (h : Horizontal P Q T r s a b) (hz : Below P Q (r*b) j)
    (h₀ : (row T).rootMultiplicity 0 = m)
    (hs : ∀ t : K, t ≠ 0 → 0 < (row T).rootMultiplicity t → (row T).rootMultiplicity t = d)
    (hd : d < b) (hp : (j+1)*d < (p+1)*b)
    (hk : 0 < k) (hb : k*b ≤ a)
    (hl : d*w+p*a < d*((j+1)*k)+p*m)
    (hc : ∀ {A R}, Fraction P (y K^j*Q) (r*b) A R → A*slice P (r*b) ≠ 0 →
        slice R (r*b-1) ≠ 0 →
        (A*slice P (r*b)).rootMultiplicity 0 ≤ (slice R (r*b-1)).rootMultiplicity 0+w) :
    NullResidue P (y K^j*Q) (r*b) := by
  obtain ⟨htop,hdeg,ho⟩ := h.top_orders
  have hm := Nat.mul_pos h.data.left_pos h.pos
  have hh := (h.minimal.horizontal h.left).bound
  obtain ⟨_,hq⟩ := bound_exists (y K^j*Q) (axis 1)
  obtain ⟨l,R,g⟩ := fraction hh hm hq
  have hA := pow_ne_zero l htop
  have ht := mul_ne_zero hA htop
  refine ⟨_,_,hA,g,?_⟩
  by_contra hn
  have hi := MomentOrder.infinity g hz hh hm hA htop hn h.minimal.keller (b := 1) (by
    intro i hi
    have hu := degree_mem hi
    rw [degree_pair,h.data.left,mul_add] at hu
    rw [hdeg,wt_dir,Nat.cast_one,mul_one,mul_one,mul_one]
    omega) hk (by rw [hdeg,mul_left_comm]; exact Nat.mul_le_mul_left _ hb)
  have hx (n : ℕ) := pow_ne_zero n (X_ne_zero (R := K))
  have hb' := mul_ne_zero (pow_ne_zero d ht) (hx (p*m))
  have ha' := mul_ne_zero (pow_ne_zero d hn) (hx (d*w))
  have hc' := mul_ne_zero ha' (pow_ne_zero p h.ne)
  have hu : (slice P (r*b)^l*slice P (r*b))^d * X^(p*m) ∣
      slice R (r*b-1)^d * X^(d*w) * row T^p := by
    apply GD.dvd_of_orders hb'
    intro t
    rw [rootMultiplicity_mul hb',rootMultiplicity_mul hc',rootMultiplicity_mul ha',
      order_pow ht,order_pow hn,order_pow h.ne,order_pow X_ne_zero,order_pow X_ne_zero]
    by_cases h' : t = 0
    · rw [h',h₀,simple_order (f := (X:K[X])) (by simp) (by simp),mul_one,mul_one,← mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left d (hc g ht hn)) _
    rw [rootMultiplicity_eq_zero (p := X) (by simp [IsRoot,h']),mul_zero,mul_zero,
      add_zero,add_zero]
    rcases Nat.eq_zero_or_pos ((row T).rootMultiplicity t) with he|he
    · rw [rootMultiplicity_mul ht,order_pow htop,ho,he]
      simp
    have ht' := hs t h' he
    rw [ht',mul_comm p,← mul_add]
    exact Nat.mul_le_mul_left d (side_cost h hz g ht hn ht' hd hp)
  have hv := natDegree_le_of_dvd hu hc'
  rw [natDegree_mul (pow_ne_zero d ht) (hx _),natDegree_mul ha' (pow_ne_zero p h.ne),
    natDegree_mul (pow_ne_zero d hn) (hx _),natDegree_X_pow,natDegree_X_pow,
    natDegree_pow,natDegree_pow,natDegree_pow,h.degree] at hv
  have hi' := Nat.mul_le_mul_left d hi
  rw [mul_add] at hi'
  omega

/-- An initial zero interval at the main place and the floor bounds at
the other places force every test up to the given length. -/
theorem tests (h : Horizontal P Q T r s a b)
    (h₀ : (row T).rootMultiplicity 0 = m)
    (hs : ∀ t : K, t ≠ 0 → 0 < (row T).rootMultiplicity t → (row T).rootMultiplicity t = d)
    (ht : Series P Q U V (r*b) u v e)
    (hv : 0 < v) (hd : d < b) (hk : 0 < k) (hb : k*b ≤ a)
    (hi : i < N)
    (hc : ∀ j < l, ∀ {B W}, Piece U (y K^j*V) B W (r*b) N → X^i ∣ slice W (r*b-1))
    (hl : ∀ j < l, d*((e+u*j-i)/v)+((j+1)*d/b)*a < d*((j+1)*k)+((j+1)*d/b)*m) :
    ∀ j < l, Test U V (r*b) N i j := by
  have hz (j : ℕ) (hj : j ≤ l) : Below P Q (r*b) j := by
    induction j with
    | zero => exact Below.start
    | succ j ih =>
      have hu : Below P Q (r*b) j := ih (by omega)
      apply Below.succ hu
      apply vanish h hu h₀ hs hd _ hk hb (hl j hj)
      · intro A R g ha hn
        have ho := cost ht.at_zero g hv ha hn hi (hc j hj)
        by_contra! hx
        have hw := Nat.mul_le_mul_left v hx
        rw [Nat.succ_eq_add_one,mul_add,mul_add,mul_one] at hw
        have he := Nat.mod_add_div (e+u*j-i) v
        have he' := Nat.mod_lt (e+u*j-i) hv
        omega
      · have he := Nat.mod_add_div ((j+1)*d) b
        have he' := Nat.mod_lt ((j+1)*d) h.pos
        rw [Nat.succ_mul _ b,mul_comm _ b]
        omega
  intro j hj
  exact Test.plain (ht.read (Below.monomial (hz l le_rfl) hj) hv h.top_orders.1 hi)

end J2.LightRows
