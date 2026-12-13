module

public import J2.GD.Positive.Theta
public import J2.Univariate.ClockRoots

/-! # The polynomial part at infinity, computed by finite cancellation -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n D : ℕ} {f g h : Polynomial K}

/-- The normalization of the leading coefficient is independent of f.
For monic f this is the ordinary positive part of f^(m/n). -/
structure Part (m n D : ℕ) (f g : Polynomial K) : Prop where
  den : 0 < n
  ratio : m*f.natDegree = n*D
  monic : g.Monic
  degree : g.natDegree = D
  low : (theta m n f g).natDegree < f.natDegree

variable [CharZero K]

theorem part_step (hn : 0 < n) (hr : m*f.natDegree = n*D)
    (hf : 0 < f.natDegree) (hg : g.Monic) (hd : g.natDegree = D)
    (hl : f.natDegree ≤ (theta m n f g).natDegree) :
    ∃ h : Polynomial K, h.Monic ∧ h.natDegree = D ∧
      (theta m n f h).natDegree < (theta m n f g).natDegree := by
  let e := (theta m n f g).natDegree-f.natDegree
  have he : e < D := by
    have ht := theta_drop (g := g) (by rwa [hd]) hf (m := m) (n := n)
    unfold e
    omega
  have hf' : f ≠ 0 := fun hz => by rw [hz,natDegree_zero] at hf; omega
  have hp : 0 < (theta m n f g).natDegree := hf.trans_le hl
  have hp' : theta m n f g ≠ 0 := fun hz => by rw [hz,natDegree_zero] at hp; omega
  have he' : m*f.natDegree ≠ n*(X^e:Polynomial K).natDegree := by
    rw [hr,natDegree_X_pow]
    exact (Nat.mul_lt_mul_of_pos_left he hn).ne'
  obtain ⟨hx,h₁⟩ := theta_degree hf' (pow_ne_zero e X_ne_zero) he'
  rw [natDegree_X_pow,show f.natDegree+e = (theta m n f g).natDegree by unfold e; omega] at h₁
  obtain ⟨b,hb⟩ := lower_natDegree hx hp' h₁ hp
  have hle : (C b*X^e).natDegree < g.natDegree := by
    by_cases hz : b = 0
    · rw [hz,map_zero,zero_mul,natDegree_zero]; omega
    rw [natDegree_C_mul hz,natDegree_X_pow,hd]; exact he
  exact ⟨g-C b*X^e,hg.sub_of_left (degree_lt_degree hle),
    (natDegree_sub_eq_left_of_natDegree_lt hle).trans hd,by rwa [theta_sub,theta_scale]⟩

theorem part_exists (hn : 0 < n) (hr : m*f.natDegree = n*D) (hf : 0 < f.natDegree) :
    ∃ g : Polynomial K, Part m n D f g := by
  suffices ∀ g : Polynomial K, g.Monic → g.natDegree = D →
      ∃ h : Polynomial K, Part m n D f h from this _ (monic_X_pow D) (natDegree_X_pow D)
  intro g hg hd
  induction hk : (theta m n f g).natDegree using Nat.strong_induction_on generalizing g with
  | h k ih =>
    rcases lt_or_ge k f.natDegree with h|h
    · exact ⟨g,hn,hr,hg,hd,hk.trans_lt h⟩
    obtain ⟨l,hl,h₁,h₂⟩ := part_step hn hr hf hg hd (h.trans_eq hk.symm)
    exact ih _ (h₂.trans_eq hk) l hl h₁ rfl

theorem theta_unique (hn : 0 < n) (hr : m*f.natDegree = n*D)
    (hg : (theta m n f g).natDegree < f.natDegree)
    (hh : (theta m n f h).natDegree < f.natDegree)
    (hc : g.coeff D = h.coeff D) :
    g = h := by
  have hf : f ≠ 0 := fun hz => by rw [hz,natDegree_zero] at hg; omega
  by_contra hne
  have ht : (g-h).natDegree ≠ D := by
    intro ht
    exact leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)
      (by rw [← coeff_natDegree,ht,coeff_sub,hc,sub_self])
  have h₁ := (theta_degree hf (sub_ne_zero.mpr hne)
    (m := m) (n := n) (by rw [hr]; exact fun h => ht (Nat.mul_left_cancel hn h.symm))).2
  rw [theta_sub] at h₁
  have := (natDegree_sub_le _ _).trans_lt (max_lt hg hh)
  omega

theorem Part.unique (hg : Part m n D f g) (hh : Part m n D f h) : g = h := by
  apply theta_unique hg.den hg.ratio hg.low hh.low
  have he := hg.monic.coeff_natDegree.trans hh.monic.coeff_natDegree.symm
  rwa [hg.degree,hh.degree] at he

end J2.GD
