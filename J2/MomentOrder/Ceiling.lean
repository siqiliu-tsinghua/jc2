module

public import J2.MomentOrder.Lower
public import J2.Residue.TiltedMoment

/-! # A degree ceiling for the first nonzero moment of a monic table -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T : Plane K} {f g : K[X]}
    {m k d p q i j N E F : ℕ} {c : ℤ} {v w z : K}

open scoped Classical
variable {n γ E' F' : ℕ}

def Prefix (P Q : Plane K) (m n γ d : ℕ) : Prop :=
  ∀ p < d, ∃ S, Table P (y K^p*Q) S m (p+n) γ ∧ ∀ i, entry S i (m-1) = 0

theorem moment_table (t : Table P Q R m n γ) (hm : 0 < m) (hγ : 0 < γ) (d : ℕ) :
    ∃ S, Table P (y K^d*Q) S m (d+n) γ := by
  refine table t.monic hm hγ t.first ?_
  rw [Nat.cast_add,add_mul]
  exact ((bound_y K _).pow _).mul t.second

theorem Prefix.succ (h : Prefix P Q m n γ d) (g : Table P (y K^d*Q) S m (d+n) γ)
    (hg : ∀ i, entry S i (m-1) = 0) : Prefix P Q m n γ (d+1) := by
  intro p hp
  rcases (Nat.le_of_lt_succ hp).eq_or_lt with rfl|hl
  · exact ⟨_,g,hg⟩
  exact h p hl

theorem Prefix.reverse (t : Table P Q R m n γ) (h : Prefix P Q m n γ d) (N i : ℕ) :
    Initial (invert γ m P) (invert γ n Q) (invert γ m P) m N i d := by
  intro p hp
  obtain ⟨S,g,hg⟩ := h p hp
  have hv := g.reverse N
  rw [t.invert_moment] at hv
  refine ⟨_,hv,fun j _ => ?_⟩
  by_contra hn
  have hu := g.numerator.invert_level _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,mul_one,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul] at hu
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' (Nat.cast_le.mp hu)
  rw [g.reverse_entry (i := r) (by rw [hr,add_assoc]),hg] at hn
  exact hn rfl

theorem Prefix.poly (h : Prefix P Q m n γ d) (g : Table P (y K^d*Q) S m (d+n) γ)
    (hf : f.Monic) (hd : f.natDegree = d) (N i : ℕ) :
    Probe P (vertical f*Q) (border P) m N i (entry S i (m-1)) := by
  have hp (p : ℕ) (hp : p ≤ d) : Probe P (y K^p*Q) (border P) m N i
      (if p = d then entry S i (m-1) else 0) := by
    rcases hp.eq_or_lt with rfl|hl
    · exact ⟨_,_,g.forward N,rfl,(ite_eq_left rfl).symm⟩
    obtain ⟨_,hw,hz⟩ := h p hl
    exact ⟨_,_,hw.forward N,rfl,by rw [hz,ite_eq_right hl.ne]⟩
  have ht := Probe.apply_poly hp hd.le
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))] at ht
  · rwa [ite_eq_left rfl,← hd,coeff_natDegree,hf.leadingCoeff,one_mul] at ht
  intro q hq he
  rw [ite_eq_right he,mul_zero]

theorem reverse_ceiling [CharZero K] [IsAlgClosed K] (t : Table P Q R m n γ) (hm : 0 < m)
    (hs : Ratio (invert γ m P) (invert γ n Q) E' F' c)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : c*m ≤ E')
    (h : Prefix P Q m n γ d) (g : Table P (y K^d*Q) S m (d+n) γ)
    (hn : entry S i (m-1) ≠ 0) :
    i*m+E*m ≤ F*m+(d+1)*E := by
  have hu := g.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,mul_one,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul] at hu
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' (Nat.cast_le.mp hu)
  have huv : i+j+(m-1)*γ = (d+n)*γ := by omega
  have hv := g.reverse (j+2*E'+1)
  rw [t.invert_moment] at hv
  have hh : ((d:ℤ)+1)*E' ≤ ((E':ℤ)+j-F')*m := by
    by_contra! hh
    have hz := order hv hm hs hc' (by omega) hh (h.reverse t _ _)
    rw [g.reverse_entry huv] at hz
    exact hn hz
  have h₁ : (E:ℤ)+E' = m*(γ:ℤ) := by exact_mod_cast he
  have h₂ : (F:ℤ)+F' = n*(γ:ℤ) := by exact_mod_cast hf
  have h₃ : (i:ℤ)+j+(m-1:ℕ)*γ = (d+(n:ℤ))*γ := by exact_mod_cast huv
  rw [Nat.cast_sub hm,Nat.cast_one] at h₃
  zify
  linear_combination hh + (m:ℤ)*h₃ + ((m:ℤ)-d-1)*h₁ - (m:ℤ)*h₂

theorem ceiling [CharZero K] [IsAlgClosed K] (t : Table P Q R m n γ) (hm : 0 < m)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : (γ-c)*m ≤ E')
    (h : Prefix P Q m n γ d) (g : Table P (y K^d*Q) S m (d+n) γ)
    (hn : entry S i (m-1) ≠ 0) :
    i*m+E*m ≤ F*m+(d+1)*E := by
  exact reverse_ceiling t hm (ratio_of_source (t.source hs hc he hf)) he hf hc' h g hn

theorem Prefix.test (h : Prefix P Q m n γ d) (g : Table P (y K^d*Q) S m (d+n) γ)
    (hf : f.Monic) (hd : f.natDegree = d) (N i : ℕ) :
    AtIndex P (vertical f*Q) m N i (entry S i (m-1)) := by
  obtain ⟨B,T,ht,_,he⟩ := h.poly g hf hd N i
  exact ⟨B,T,ht,he⟩

/-- Each lower row can be killed with its own monic polynomial.
The output is a test with the desired top weight at any index above
the reverse degree bound. -/
theorem reverse_test [CharZero K] [IsAlgClosed K] (t : Table P Q R m n γ) (hm : 0 < m)
    (hγ : 0 < γ) (hs : Ratio (invert γ m P) (invert γ n Q) E' F' c)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : c*m ≤ E')
    (hd : f.natDegree = d) (hmon : f.Monic) (hi : F*m+(d+1)*E < i*m+E*m)
    (h₀ : ∀ p < d, ∀ j, j*m+E*m ≤ F*m+(p+1)*E →
      ∃ g : K[X], g.Monic ∧ g.natDegree = p ∧
        ∀ v, AtIndex P (vertical g*Q) m N j v → v = 0) :
    AtIndex P (vertical f*Q) m N i 0 := by
  have hv (p : ℕ) (hp : p ≤ d) : Prefix P Q m n γ p := by
    induction p with
    | zero => intro q hq; omega
    | succ p ih =>
      have ht := ih (by omega)
      obtain ⟨S,hu⟩ := moment_table t hm hγ p
      refine ht.succ hu (fun j => ?_)
      by_contra hn
      obtain ⟨g,hg,hp',hx⟩ := h₀ p hp j (reverse_ceiling t hm hs he hf hc' ht hu hn)
      exact hn (hx _ (ht.test hu hg hp' N j))
  obtain ⟨S,hS⟩ := moment_table t hm hγ d
  have hb := hv d le_rfl
  have hz : entry S i (m-1) = 0 := by
    by_contra hn
    exact hi.not_ge (reverse_ceiling t hm hs he hf hc' hb hS hn)
  exact hz ▸ hb.test hS hmon hd N i

theorem top_test [CharZero K] [IsAlgClosed K] (t : Table P Q R m n γ) (hm : 0 < m)
    (hγ : 0 < γ) (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (he : E+E' = m*γ) (hf : F+F' = n*γ) (hc' : (γ-c)*m ≤ E')
    (hd : f.natDegree = d) (hmon : f.Monic) (hi : F*m+(d+1)*E < i*m+E*m)
    (h₀ : ∀ p < d, ∀ j, j*m+E*m ≤ F*m+(p+1)*E →
      ∃ g : K[X], g.Monic ∧ g.natDegree = p ∧
        ∀ v, AtIndex P (vertical g*Q) m N j v → v = 0) :
    AtIndex P (vertical f*Q) m N i 0 := by
  exact reverse_test t hm hγ (ratio_of_source (t.source hs hc he hf)) he hf hc' hd hmon hi h₀

end J2.MomentOrder
