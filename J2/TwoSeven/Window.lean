module

public import J2.TwoSeven.Source
public import J2.Residue.Unpad
public import J2.Local.Unpad
public import J2.Good.Dilation

/-! # The finite two-center Laurent table after the quadratic substitution -/

@[expose] public section
noncomputable section
namespace J2.TwoSeven
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {h J : K} {e : ℕ}

def angular (e : ℕ) (P : Plane K) := reindex (inward 1 2) (-↑(7*e:ℕ)) 1 P

def Slot (e i j : ℕ) :=
  i ≤ 2*e ∧ j ≤ 7*e+i ∧ i+j ≤ 9*e ∧ (i+j)%2 = e%2

instance (e i j : ℕ) : Decidable (Slot e i j) := by unfold Slot; infer_instance

structure Window (P : Plane K) (e : ℕ) (h : K) : Prop where
  support : ∀ i j : ℕ, entry P i j ≠ 0 → Slot e i j
  lead : ∀ i : ℕ, entry P i (7*e+i) = (e.choose i : K)*h^i

structure Table (P Q : Plane K) (h J d : K) : Prop where
  hp : Window P 2 h
  hq : Window Q 3 h
  source : localJac 2 3 P Q = C J * (1-C d*x K^2)^5

theorem Strip.window (s : Strip P e h) : Window (angular e P) e h := by
  constructor
  · intro i j hij
    obtain ⟨d,hd,he⟩ := reindex_hit (mem_support_iff.mpr hij)
    have h₀ := s.low d hd
    have h₁ := s.high d hd
    have h₂ := s.total d hd
    rw [idx_eq_iff,wt_inward] at he
    rw [wt_inward] at h₀
    rw [wt_dir] at h₁ h₂
    unfold Slot
    omega
  · intro i
    have hz : zoom 1 2 P = x K^(7*e)*angular e P := zoom_eq s.low
    have he := entry_zoom 1 (by decide : 0 < 2) P 0 (7*e+i)
    rw [hz,mul_zero,one_mul,zero_add,Nat.add_comm (7*e) i,entry_pad] at he
    rw [Nat.add_comm (7*e) i,he,entry,← border_coeff,s.initial,mul_pow,← pow_mul,
      Polynomial.coeff_X_pow_mul]
    have hc := Good.coeff_dilate h ((1+Polynomial.X)^e) i
    rw [map_pow,map_add,map_one,Good.dilate_X,Polynomial.coeff_one_add_X_pow] at hc
    exact hc

theorem changed_source (J : K) : reindex (inward 1 2) (-34) 1
    (C J*x K^17*line K^5) = C J*(x K^2-1)^5 := by
  have hp : Bound (inward 1 2) (C J*x K^17) (-34) :=
    ((bound_x K _).pow 17).C_mul _
  have hq : Bound (inward 1 2) (line K^5) 0 := (line_low.bound.pow 5).mono (by decide)
  have hh : reindex (inward 1 2) (-34) 1 (C J*x K^17) = C J := by
    have ht := reindex_xy (inward 1 2) (-34) 17 0 J
    norm_num at ht
    exact ht
  have h₀ : reindex (inward 1 2) 0 1 (line K^5) = (x K^2-1)^5 := by
    have he := (zoom_zero (line K^5) 1 2).symm
    rw [zoom,line,map_pow (subst _ _),map_sub (subst _ _),subst_x,map_one] at he
    exact he
  have he := hp.reindex_mul hq 1
  rw [add_zero,hh,h₀] at he
  exact he

theorem Joint.table (s : Joint P Q h J) :
    Table (angular 2 P) (angular 3 Q) h (-2*J) 1 := by
  refine ⟨s.left.window,s.right.window,?_⟩
  have he := reindex_inward s.left.low s.right.low 8 12
  rw [s.equation,reindex_int_mul] at he
  norm_num at he
  rw [changed_source] at he
  rw [angular,angular]
  norm_num
  rw [he,map_ofNat]
  ring

end J2.TwoSeven
