module

public import J2.Residue.LinearWeight
public import J2.Seventeen.Outside.Lower
public import J2.Seventeen.Physical

/-! # Reading a linear combination of entries on the exterior chart -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

variable {W : Plane K} {M : ℕ → ℕ → K} {v u c d : K}

/-- The tested entry together with its multiplier on the selected face. -/
def Sample (P Q : Plane K) (a b i j : ℕ) (G : Plane K) (v : K) : Prop :=
  ∃ A S, Table P (A*Q) S 42 (j+63) 4 ∧
    Level (dir 1 4) A j ∧ Level (dir b a) A j ∧
    reindex (dir b a) (j*(a:ℤ)) 1 A = G ∧ entry S i 41 = v

theorem Moments.sample (h : Moments 21 4 P Q M) (a b i j : ℕ) :
    Sample P Q a b i j (y K^j) (M i j) := by
  obtain ⟨S,t,he⟩ := h j
  exact ⟨_,S,t,(bound_y K (dir 1 4)).pow j,(bound_y K (dir b a)).pow j,
    reindex_ypow K _ _,he _⟩

theorem Sample.sub (h : Sample P Q a b (i+1) j G v)
    (g : Sample P Q a b i k W u) (hk : k < j) (he : b+k*a = j*a) (c : K) :
    Sample P Q a b (i+1) j (G-MvPolynomial.C c*W) (v-c*u) := by
  obtain ⟨A,S,hs,hA,hA',heA,hv⟩ := h
  obtain ⟨B,T,ht,hB,hB',heB,hu⟩ := g
  have eq : dir b a 0 + (k:ℤ)*a = j*(a:ℤ) := by rw [dir_zero]; exact_mod_cast he
  refine ⟨_,_,hs.subtract_x ht (by omega) c,offset hA hB (by simp; omega) _,
    offset hA' hB' eq.le _,?_,?_⟩
  · unfold Level at hB'
    rw [dir_one] at hB'
    rw [map_sub,heA,reindex_C_mul,← eq,(bound_x K _).reindex_mul hB',reindex_x,
      one_mul,heB]
  rw [entry_offset,hv,hu]

abbrev outside (P : Plane K) (a b : ℕ) := reindex (dir b a) (42*(a:ℤ)) 1 P

theorem Sample.pole [CharZero K] [IsAlgClosed K]
    (g : Sample P Q a b i j G v) (h : Column 21 4 P Q R H J)
    (hp : Level (dir b a) P 42) (hb : 0 < b) (ha : 2*b ≤ 7*a) (hu : a ≤ 2*b)
    (hi : i ≤ 8) (hj : j ≤ 5) (hv : v ≠ 0) :
    ∃ z k, WeightedPole (outside P a b) G (42*a-12*b)
      (((j:ℤ)+1)*a-((i:ℤ)-6)*b) z k := by
  obtain ⟨A,S,hs,hG,hg,rfl,rfl⟩ := g
  let u := 4*b-a
  let d := (j+22)*4-i
  let l := b*d+u*(41-j)
  have h₁ : i+d+(2*21-1)*4 = (j+3*21)*4 := by unfold d; omega
  have h₂ : l+u*j = b*d+u*(2*21-1) := by
    unfold l
    rw [Nat.mul_sub u 41 j,show 2*21-1 = 41 by rfl]
    have := Nat.mul_le_mul_left u (show j ≤ 41 by omega)
    omega
  have hp' := h.table.weighted_pole hs h.source (by decide) (L := 156) (H := 234)
    rfl rfl (by decide) hG hg hp hb (by unfold u; omega : u+a = b*4)
    (by decide) h₁ h₂ (by unfold u; omega) (by unfold u; omega)
    (k := 42*a-12*b) (by unfold u; omega) hv
  have he : (↑(42*a-12*b:ℕ):ℤ)+l-↑(b*234:ℕ) =
      ((j:ℤ)+1)*a-((i:ℤ)-6)*b := by
    unfold l d u
    simp only [Nat.cast_sub (by omega : 12*b ≤ 42*a),Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (by omega : i ≤ (j+22)*4),Nat.cast_sub (by omega : a ≤ 4*b),
      Nat.cast_sub (by omega : j ≤ 41),Nat.cast_ofNat]
    ring
  rw [he] at hp'
  exact hp'

abbrev Hit (P G : Plane K) (a b : ℕ) (t : ℤ) (z : K) (k : ℕ) :=
  WeightedPole (outside P a b) G (42*a-12*b) t z k

theorem Frame.border_eq (r : Frame P a b) :
    border (outside P a b) = edge P a b :=
  r.level.border_reindex 1

theorem Frame.hit {t : ℤ} (r : Frame P a b) (h : Hit P G a b t z k) :
    (edge P a b).rootMultiplicity z = k ∧ 6 ∣ k ∧ k ≤ 42 := by
  have he := h.order
  rw [r.border_eq] at he
  rw [← he]
  exact ⟨rfl,r.step _,(order_le_degree _ _).trans_eq r.degree⟩

theorem below_one (hp : Level (dir b a) P 42) (ha : a < b) : entry P 1 41 = 0 := by
  by_contra hn
  have hv := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,dir_one] at hv
  omega

variable [CharZero K] [IsAlgClosed K]

theorem Frame.mass (r : Frame P a b) (hr : (edge P a b).rootMultiplicity 0 < 42) :
    (edge P a b).rootMultiplicity 0+6*b ≤ 42 := by
  obtain ⟨z,_,hz,ht⟩ := (primitive_gaps r.cop).order_at_zero r.ne (hr.trans_eq r.degree.symm)
  have := Nat.mul_le_mul_left b (Nat.le_of_dvd hz (r.step z))
  rw [r.degree] at ht
  omega

omit [IsAlgClosed K] in
theorem Frame.orbit (r : Frame P a b) (hz : z ≠ 0) :
    (edge P a b).rootMultiplicity 0+b*(edge P a b).rootMultiplicity z ≤ 42 :=
  ((primitive_gaps r.cop).mass r.ne hz).trans_eq r.degree

theorem Sample.vanish (g : Sample P Q a b i j G v) (h : Column 21 4 P Q R H J)
    (hp : Level (dir b a) P 42) (hb : 0 < b) (ha : 2*b ≤ 7*a) (hu : a ≤ 2*b)
    (hi : i ≤ 8) (hj : j ≤ 5) {t : ℤ} (ht : ((j:ℤ)+1)*a-((i:ℤ)-6)*b = t)
    (kill : ∀ z k, Hit P G a b t z k → False) : v = 0 := by
  by_contra hn
  obtain ⟨z,k,hz⟩ := g.pole h hp hb ha hu hi hj hn
  rw [ht] at hz
  exact kill z k hz

end J2.Seventeen
