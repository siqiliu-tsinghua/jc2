module

public import J2.MomentOrder.Isolate
public import J2.MomentOrder.Chart
public import J2.Poles.Nodes

/-! # Local Taylor bounds that force separate vanishing on a full table -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : K[X]}
    {m n k d p q i j N E F γ E' F' : ℕ} {c : ℤ} {v z : K}

open scoped Classical

/-- Local upper bounds on the number of Taylor coefficients. At index i
they are small enough in aggregate to be separated by the reverse bound. -/
def Sparse (P Q : Plane K) (m N E F i : ℕ) : Prop :=
  ∃ (μ : K → ℕ) (d : ℕ), (∑ t ∈ (border P).roots.toFinset, μ t) ≤ d ∧
    (d = 0 ∨ F*m+d*E < i*m+E*m) ∧
    ∀ t ∈ (border P).roots.toFinset, ∀ q v, μ t ≤ q →
      Value (center t P) (y K^q*center t Q) ((border P).rootMultiplicity t) N i v → v = 0

variable [CharZero K] [IsAlgClosed K]

theorem quiet_power_of {l : ℕ} (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n)
    (hb : (border P).Monic) (hd : (border P).natDegree = m)
    (hm : 0 < m) (hγ : 0 < γ) (he : E+E' = m*γ) (hf : F+F' = n*γ)
    (hc' : (γ-c)*m ≤ E') (hi : i < N)
    (hw : ∀ j ≤ i, (∀ p < j, Quiet P (Q^l) N p) → Sparse P (Q^l) m N E (F*l) j) :
    Quiet P (Q^l) N i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hpast : ∀ p < i, Quiet P (Q^l) N p := fun p hp =>
      ih p hp (by omega) (fun j hj => hw j (by omega))
    obtain ⟨μ,d,hμ,hd',hcap⟩ := hw i le_rfl hpast
    refine isolate hm hi hb hd hμ hcap ?_
    intro p hp'
    have hlim : F*l*m+(p+1)*E < i*m+E*m := by
      have := hd'.resolve_left (by omega)
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right E hp') _) this
    rw [← vertical_X,← map_pow]
    refine power_top hs hc hp hq hd hm hγ he hf hc' (natDegree_X_pow p)
      (monic_X_pow _) hlim ?_
    intro q hq' j hj
    have hj' : j < i := by
      apply Nat.lt_of_mul_lt_mul_right (a := m)
      have := Nat.mul_le_mul_right E (show q+1 ≤ p+1 by omega)
      omega
    exact ⟨X^q,monic_X_pow _,natDegree_X_pow _,
      fun _ h => (hpast j hj').global hm (by omega) hb hd h⟩

theorem quiet_power {l : ℕ} (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n)
    (hb : (border P).Monic) (hd : (border P).natDegree = m)
    (hm : 0 < m) (hγ : 0 < γ) (he : E+E' = m*γ) (hf : F+F' = n*γ)
    (hc' : (γ-c)*m ≤ E') (hi : i < N)
    (hw : ∀ j ≤ i, Sparse P (Q^l) m N E (F*l) j) :
    Quiet P (Q^l) N i := by
  exact quiet_power_of hs hc hp hq hb hd hm hγ he hf hc' hi (fun j hj _ => hw j hj)

theorem quiet_of (t : Table P Q R m n γ) (hm : 0 < m) (hγ : 0 < γ)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : (γ-c)*m ≤ E')
    (hi : i < N) (hw : ∀ j ≤ i, (∀ p < j, Quiet P Q N p) → Sparse P Q m N E F j) :
    Quiet P Q N i := by
  have ht := quiet_power_of (l := 1) hs hc t.first t.second t.monic.border_monic
    t.monic.border_degree hm hγ he hf hc' hi (by simpa)
  rwa [pow_one] at ht

theorem quiet (t : Table P Q R m n γ) (hm : 0 < m) (hγ : 0 < γ)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : (γ-c)*m ≤ E')
    (hi : i < N) (hw : ∀ j ≤ i, Sparse P Q m N E F j) :
    Quiet P Q N i := by
  have ht := quiet_power (l := 1) hs hc t.first t.second t.monic.border_monic
    t.monic.border_degree hm hγ he hf hc' hi (by simpa)
  rwa [pow_one] at ht

open Poles

omit [IsAlgClosed K] [CharZero K] in
theorem sparse_group {r w l : ℕ} (hb : border P = f^r) (hn : f ≠ 0)
    (hcard : (group f k).card ≤ l) (hi : w = 0 ∨ F*m+l*w*E < i*m+E*m)
    (hc : ∀ t : K, 0 < f.rootMultiplicity t → ∀ q v,
      (f.rootMultiplicity t = k → w ≤ q) →
      Value (center t P) (y K^q*center t Q) (r*f.rootMultiplicity t) N i v → v = 0) :
    Sparse P Q m N E F i := by
  let μ (t : K) := if f.rootMultiplicity t = k then w else 0
  have hs (t : K) (ht : t ∈ (border P).roots.toFinset) : 0 < f.rootMultiplicity t := by
    rw [hb,GD.root_mem (pow_ne_zero _ hn),order_pow hn] at ht
    exact Nat.pos_of_mul_pos_left ht
  refine ⟨μ,l*w,?_,hi.imp (fun h => by rw [h,mul_zero]) id,?_⟩
  · have hsub : (border P).roots.toFinset ⊆ f.roots.toFinset :=
      fun t ht => (GD.root_mem hn).mpr (hs t ht)
    refine (Finset.sum_le_sum_of_subset hsub (f := μ)).trans ?_
    unfold μ
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  intro t ht q v hq hv
  rw [hb,order_pow hn] at hv
  exact hc t (hs t ht) q v (fun he => by simpa [μ,he] using hq) hv

end J2.MomentOrder
