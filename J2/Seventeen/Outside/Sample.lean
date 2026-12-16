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
    {m a b i j k γ : ℕ} {w : Weight}

variable {W : Plane K} {M : ℕ → ℕ → K} {v u c d : K}

/-- The tested entry together with its multiplier on the selected face. -/
def Sample (m : ℕ) (P Q : Plane K) (a b i j : ℕ) (G : Plane K) (v : K) : Prop :=
  ∃ A S, Table P (A*Q) S (2*m) (j+3*m) 4 ∧
    Level (dir 1 4) A j ∧ Level (dir b a) A j ∧
    reindex (dir b a) (j*(a:ℤ)) 1 A = G ∧ entry S i (2*m-1) = v

theorem Moments.sample (h : Moments m 4 P Q M) (a b i j : ℕ) :
    Sample m P Q a b i j (y K^j) (M i j) := by
  obtain ⟨S,t,he⟩ := h j
  exact ⟨_,S,t,(bound_y K (dir 1 4)).pow j,(bound_y K (dir b a)).pow j,
    reindex_ypow K _ _,he _⟩

theorem Sample.sub (h : Sample m P Q a b (i+1) j G v)
    (g : Sample m P Q a b i k W u) (hk : k < j) (he : b+k*a = j*a) (c : K) :
    Sample m P Q a b (i+1) j (G-MvPolynomial.C c*W) (v-c*u) := by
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

abbrev outside (m : ℕ) (P : Plane K) (a b : ℕ) := reindex (dir b a) (↑(2*m:ℕ)*(a:ℤ)) 1 P

theorem Sample.pole [CharZero K] [IsAlgClosed K]
    (g : Sample m P Q a b i j G v) (h : Column m 4 P Q R H J)
    (hp : Level (dir b a) P (2*m)) (hb : 0 < b) (ha : 12*b ≤ 2*m*a) (hu : a ≤ 2*b)
    (hi : i ≤ 9) (hj : j ≤ 14) (hv : v ≠ 0) :
    ∃ z k, WeightedPole (outside m P a b) G (2*m*a-12*b)
      (((j:ℤ)+1)*a-((i:ℤ)-6)*b) z k := by
  obtain ⟨A,S,hs,hG,hg,rfl,rfl⟩ := g
  have hm := h.multiple
  let u := 4*b-a
  let d := (j+m+1)*4-i
  let l := b*d+u*(2*m-1-j)
  have h₁ : i+d+(2*m-1)*4 = (j+3*m)*4 := by unfold d; omega
  have h₂ : l+u*j = b*d+u*(2*m-1) := by
    unfold l
    rw [Nat.mul_sub u (2*m-1) j]
    have := Nat.mul_le_mul_left u (show j ≤ (2*m-1) by omega)
    omega
  have hu : u+a = b*4 := by unfold u; omega
  have he' : b*(8*m-12) = u*(2*m)+(2*m*a-12*b) := by
    rw [Nat.mul_sub,show b*(8*m) = u*(2*m)+2*m*a by rw [mul_comm u,← mul_add,hu]; ring,
      Nat.mul_comm b 12]
    omega
  have hp' := h.table.weighted_pole hs h.source (by decide) (L := 8*m-12) (H := 12*m-18)
    (by omega) (by omega) (by omega) hG hg hp hb hu
    (by omega) h₁ h₂ (by omega) (by omega)
    (k := 2*m*a-12*b) (by omega) hv
  have he : (↑(2*m*a-12*b:ℕ):ℤ)+l-↑(b*(12*m-18):ℕ) =
      ((j:ℤ)+1)*a-((i:ℤ)-6)*b := by
    unfold l d u
    simp only [Nat.cast_sub (by omega : 12*b ≤ 2*m*a),Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (by omega : i ≤ (j+m+1)*4),Nat.cast_sub (by omega : a ≤ 4*b),
      Nat.cast_sub (by omega : j ≤ (2*m-1)),Nat.cast_sub (by omega : 1 ≤ 2*m),
      Nat.cast_sub (by omega : 18 ≤ 12*m),Nat.cast_one,Nat.cast_ofNat]
    ring
  rw [he] at hp'
  exact hp'

abbrev Hit (m : ℕ) (P G : Plane K) (a b : ℕ) (t : ℤ) (z : K) (k : ℕ) :=
  WeightedPole (outside m P a b) G (2*m*a-12*b) t z k

theorem Frame.border_eq {stride : ℕ} (r : Frame m P a b stride) :
    border (outside m P a b) = edge m P a b :=
  r.level.border_reindex 1

theorem Frame.hit {t : ℤ} (r : Frame m P a b) (h : Hit m P G a b t z k) :
    (edge m P a b).rootMultiplicity z = k ∧ 6 ∣ k ∧ k ≤ (2*m) := by
  have he := h.order
  rw [r.border_eq] at he
  rw [← he]
  exact ⟨rfl,r.step _,(order_le_degree _ _).trans_eq r.degree⟩

theorem below_one (hm : 0 < m) (hp : Level (dir b a) P (2*m)) (ha : a < b) : entry P 1 (2*m-1) = 0 := by
  by_contra hn
  have hv := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,dir_one,Nat.cast_sub (by omega : 1 ≤ 2*m),Nat.cast_one] at hv
  nlinarith

variable [CharZero K] [IsAlgClosed K]

theorem Frame.mass {stride : ℕ} (r : Frame m P a b stride) (hr : (edge m P a b).rootMultiplicity 0 < (2*m)) :
    (edge m P a b).rootMultiplicity 0+stride*b ≤ (2*m) := by
  obtain ⟨z,_,hz,ht⟩ := (primitive_gaps (m := m) r.cop).order_at_zero r.ne (hr.trans_eq r.degree.symm)
  have := Nat.mul_le_mul_left b (Nat.le_of_dvd hz (r.step z))
  rw [r.degree] at ht
  rw [mul_comm stride]
  omega

omit [IsAlgClosed K] in
theorem Frame.orbit {stride : ℕ} (r : Frame m P a b stride) (hz : z ≠ 0) :
    (edge m P a b).rootMultiplicity 0+b*(edge m P a b).rootMultiplicity z ≤ (2*m) :=
  ((primitive_gaps (m := m) r.cop).mass r.ne hz).trans_eq r.degree

theorem Sample.vanish (g : Sample m P Q a b i j G v) (h : Column m 4 P Q R H J)
    (hp : Level (dir b a) P (2*m)) (hb : 0 < b) (ha : 12*b ≤ 2*m*a) (hu : a ≤ 2*b)
    (hi : i ≤ 9) (hj : j ≤ 14) {t : ℤ} (ht : ((j:ℤ)+1)*a-((i:ℤ)-6)*b = t)
    (kill : ∀ z k, Hit m P G a b t z k → False) : v = 0 := by
  by_contra hn
  obtain ⟨z,k,hz⟩ := g.pole h hp hb ha hu hi hj hn
  rw [ht] at hz
  exact kill z k hz

end J2.Seventeen
