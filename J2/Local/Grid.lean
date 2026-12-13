module

public import J2.Local.Column

/-!
# Congruences inherited at the zero root

After a sequence of changes with no re-centring, the exponents (i,j)
lie on i − A j ≡ t mod B. A pure translation cannot break this
congruence. Reindexing at the next zero root multiplies B by b.
-/

@[expose] public section
noncomputable section
open MvPolynomial
open scoped Pointwise
namespace J2

variable {K : Type*} [Field K] {P Q H U V : Plane K}
  {r s D c k a b A B : ℕ} {z : K} {t u : ℤ}

def Grid (P : Plane K) (A B : ℕ) (t : ℤ) : Prop :=
  ∀ m ∈ P.support, (B:ℤ) ∣ (m 0:ℤ) - A*(m 1:ℤ) - t

theorem grid_one (P : Plane K) : Grid P 0 1 0 := by
  intro m _
  simp

theorem grid_C (z : K) (A B : ℕ) : Grid (C z) A B 0 := by
  classical
  intro m hm
  by_cases hz : z = 0
  · simp [hz] at hm
  · rw [support_C z,ite_eq_right hz,Finset.mem_singleton] at hm
    simp [hm]

theorem grid_x (K : Type*) [Field K] (A B : ℕ) : Grid (x K) A B 1 := by
  intro m hm
  rw [x,support_X,Finset.mem_singleton] at hm
  simp [hm]

theorem Grid.mul (hp : Grid P A B t) (hq : Grid Q A B u) : Grid (P*Q) A B (t+u) := by
  intro m hm
  obtain ⟨d,hd,e,he,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  obtain ⟨i,hi⟩ := hp d hd
  obtain ⟨j,hj⟩ := hq e he
  refine ⟨i+j,?_⟩
  rw [Finsupp.add_apply,Finsupp.add_apply,Nat.cast_add,Nat.cast_add]
  linear_combination hi+hj

theorem Grid.pow (hp : Grid P A B t) (n : ℕ) : Grid (P^n) A B (n*t) := by
  induction n with
  | zero => simpa using grid_C (1:K) A B
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul hp

theorem Grid.shift (hp : Grid P A B t) (ha : B ∣ a+A) (z : K) :
    Grid (subst (x K) (shiftY a z) P) A B t := by
  have hx := grid_x K A B
  have hy : Grid (shiftY a z) A B (-A) := by
    intro m hm
    unfold shiftY at hm
    rcases Finset.mem_union.mp (support_add hm) with hm|hm
    · rw [y,support_X,Finset.mem_singleton] at hm
      simp [hm]
    · have he := ((grid_C z A B).mul (hx.pow a)) m hm
      obtain ⟨i,hi⟩ := he
      obtain ⟨j,hj⟩ := Int.natCast_dvd_natCast.mpr ha
      rw [Nat.cast_add] at hj
      exact ⟨i+j,by linear_combination hi+hj⟩
  intro m hm
  rw [P.as_sum,map_sum] at hm
  obtain ⟨d,hd,hm'⟩ := Finset.mem_biUnion.mp (support_sum hm)
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y] at hm'
  obtain ⟨i,hi⟩ := ((grid_C (P.coeff d) A B).mul ((hx.pow (d 0)).mul (hy.pow (d 1)))) m hm'
  obtain ⟨j,hj⟩ := hp d hd
  exact ⟨i+j,by linear_combination hi+hj⟩

theorem Grid.zero_child (hp : Grid P A B t) (hb : Bound (inward a b) P (-((a:ℤ)*k))) :
    Grid (centerFace (inward a b) (-((a:ℤ)*k)) 1 0 P) (a+b*A) (b*B) (b*t-a*(k:ℤ)) := by
  rw [centerFace,map_zero,add_zero,subst_id]
  intro m hm
  obtain ⟨n,hn,rfl⟩ := reindex_hit hm
  obtain ⟨i,hi⟩ := hp n hn
  rw [idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hb _ hn)),wt_inward]
  push_cast
  exact ⟨i,by linear_combination (b:ℤ)*hi⟩

theorem Grid.pure [CharZero K] (hp : Grid P A B t) (h : Split P Q H r s k a 1)
    (hz : (col H).rootMultiplicity z = k) (hr : 0 < r) (hk : 0 < k)
    (hm : idx 0 (r*k) ∈ P.support) : B ∣ a+A := by
  obtain ⟨α,_,hα,_,he,_⟩ := h.powers
  obtain ⟨β,hβ,hp'⟩ := full_multiplicity (h.col_ne (by decide)) (h.degree (by decide)) hz
  have hcol := congrArg col he
  rw [map_mul,map_pow,col_C,hp',mul_pow,← map_pow,← mul_assoc,← map_mul,← pow_mul,
    mul_comm k r] at hcol
  have hpos := Nat.mul_pos hr hk
  have hn := coeff_second_power (h.nonzero_center (by decide) hz) hpos
    (mul_ne_zero hα (pow_ne_zero r hβ))
  rw [← hcol] at hn
  obtain ⟨m,hw,hy⟩ := profile_hit (i := 1) hn
  have h₁ := inward_term hw
  rw [one_mul,hy,Nat.mul_sub,mul_one] at h₁
  have h₂ : a ≤ a*(r*k) := Nat.le_mul_of_pos_right _ hpos
  obtain ⟨i,hi⟩ := hp m (mem_face_iff.mp hw).1
  obtain ⟨j,hj⟩ := hp _ hm
  rw [show m 0 = a by omega,hy,Nat.cast_sub hpos,Nat.cast_one] at hi
  rw [idx_left,idx_right,Nat.cast_zero] at hj
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_add]
  exact ⟨i-j,by linear_combination hi-hj⟩

theorem Shifts.grid [CharZero K] (path : Shifts r s c k P Q U V) (h : Chart P Q r s D c k)
    (hp : Grid P A B t) : Grid U A B t := by
  suffices Chart U V r s D c k ∧ Grid U A B t from this.2
  induction path with
  | refl => exact ⟨h,hp⟩
  | push _ tie _ split hz ih =>
    exact ⟨ih.1.move tie.ap _,ih.2.shift (ih.2.pure split hz h.rp h.kp ih.1.first.mem) _⟩

theorem Grid.gap (hp : Grid P A B t) (hc : Nat.Coprime a b) (hb : 0 < b)
    {i j : ℕ} (hi : (col (front P k a b)).coeff i ≠ 0)
    (hj : (col (front P k a b)).coeff j ≠ 0) (hlt : i < j) :
    ∃ q : ℕ, 0 < q ∧ j-i = b*q ∧ B ∣ (a+b*A)*q := by
  obtain ⟨m,hm,rfl⟩ := profile_hit (i := 1) hi
  obtain ⟨n,hn,rfl⟩ := profile_hit (i := 1) hj
  have h₁ := inward_term hm
  have h₂ := inward_term hn
  have h₃ : a*(n 1-m 1) = b*(m 0-n 0) := by rw [Nat.mul_sub,Nat.mul_sub]; omega
  obtain ⟨q,hq⟩ := hc.symm.dvd_of_dvd_mul_left (show b ∣ a*(n 1-m 1) by rw [h₃]; exact dvd_mul_right _ _)
  have hq' : m 0-n 0 = a*q := by
    rw [hq,mul_left_comm] at h₃
    exact Nat.mul_left_cancel hb h₃.symm
  have hmn : n 0 ≤ m 0 := by
    apply Nat.le_of_mul_le_mul_left _ hb
    have := Nat.mul_le_mul_left a hlt.le
    omega
  refine ⟨q,Nat.pos_of_mul_pos_left (hq ▸ Nat.sub_pos_of_lt hlt : 0 < b*q),hq,?_⟩
  obtain ⟨x,hx⟩ := hp m (mem_face_iff.mp hm).1
  obtain ⟨y,hy⟩ := hp n (mem_face_iff.mp hn).1
  have hi : (n 1:ℤ) - m 1 = (b:ℤ)*q := by rw [← Nat.cast_sub hlt.le,hq,Nat.cast_mul]
  have hj : (m 0:ℤ) - n 0 = (a:ℤ)*q := by rw [← Nat.cast_sub hmn,hq',Nat.cast_mul]
  apply Int.natCast_dvd_natCast.mp
  push_cast
  exact ⟨x-y,by linear_combination hx-hy-hj-(A:ℤ)*hi⟩

theorem Grid.joint [CharZero K] (hp : Grid P A B t)
    (h : Split P Q H r s k a b) (hc : Nat.Coprime a b) (hb : 0 < b) (hr : 0 < r)
    (hz : z ≠ 0) (hl : 0 < (col H).rootMultiplicity z) :
    ∃ q : ℕ, 0 < q ∧ b*q*(col H).rootMultiplicity z ≤ k-(col H).rootMultiplicity 0 ∧
      B ∣ (a+b*A)*q := by
  let m := k-(col H).rootMultiplicity 0
  by_contra! hno
  have hg : Gaps (m/(col H).rootMultiplicity z + 1) (col (front P (r*k) a b)) := by
    intro i j hi hj hlt
    obtain ⟨q,hq,he,hd⟩ := hp.gap hc hb hi hj hlt
    have h₁ : m/(col H).rootMultiplicity z < b*q := (Nat.div_lt_iff_lt_mul hl).mpr
      (lt_of_not_ge fun hle => hno q hq hle hd)
    omega
  obtain ⟨α,_,hα,_,he,_⟩ := h.powers
  have h₀ := h.col_ne hb
  have hn := mul_ne_zero (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero r h₀)
  rw [he,map_mul,col_C,map_pow] at hg
  have ht := hg.mass hn hz
  rw [Polynomial.rootMultiplicity_mul hn,Polynomial.rootMultiplicity_mul hn,
    Polynomial.rootMultiplicity_C,Polynomial.rootMultiplicity_C,zero_add,zero_add,
    order_pow h₀,order_pow h₀,Polynomial.natDegree_C_mul hα,Polynomial.natDegree_pow,
    h.degree hb,mul_left_comm _ r,← mul_add] at ht
  have hs := Nat.le_of_mul_le_mul_left ht hr
  have ht' := Nat.lt_mul_div_succ m hl
  rw [mul_comm ((col H).rootMultiplicity z)] at ht'
  unfold m at *
  omega


theorem Grid.order_bound [CharZero K] (hp : Grid P A B t)
    (h : Split P Q H r s k a b) (hc : Nat.Coprime a b) (hb : 0 < b) (hr : 0 < r)
    (hz : z ≠ 0) (hl : 0 < (col H).rootMultiplicity z) :
    ∃ q : ℕ, 0 < q ∧ b*q*(col H).rootMultiplicity z ≤ k ∧ B ∣ (a+b*A)*q := by
  obtain ⟨q,hq,hle,hdiv⟩ := hp.joint h hc hb hr hz hl
  exact ⟨q,hq,hle.trans (Nat.sub_le _ _),hdiv⟩

end J2
