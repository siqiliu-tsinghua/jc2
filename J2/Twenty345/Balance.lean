module

public import J2.Twenty345.Rate

/-! # The only balanced splitting has two classes, each of profile 2, 1, 2 -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} {c : A}

theorem num_sum {F : Type*} (s : Finset ι) (m : ι → ℕ) (x : ι → F) (k : ℕ) :
    ∑ z ∈ s.image x, num (fibre s x z) m k = num s m k := by
  have he (z : F) : (fibre s m k).filter (fun i => x i = z) = fibre (fibre s x z) m k := by
    ext i
    simp only [mem_fibre,Finset.mem_filter]
    tauto
  have hh := Finset.sum_fiberwise_of_maps_to (s := fibre s m k) (t := s.image x) (g := x)
    (fun i hi => Finset.mem_image_of_mem x (mem_fibre.mp hi).1) (fun _ => (1:ℕ))
  simpa only [he,Finset.sum_const,smul_eq_mul,mul_one,num] using hh

theorem strict_power {k : ℕ} (hu : u ≠ 0) (hn : ¬ IsUnit u) : ¬ u^(k+1) ∣ u^k := by
  intro h
  rw [pow_succ] at h
  exact hn (isUnit_iff_dvd_one.mpr
    ((mul_dvd_mul_iff_left (pow_ne_zero k hu)).mp (by rw [mul_one]; exact h)))

def Balanced (s : Finset ι) (x : ι → A) (m : ι → ℕ) : Prop :=
  ∀ z : ResidueField A, 0 < num (fibre s (red x) z) m 3 →
    Shape (fibre s (red x) z) m 2 1 2 0

theorem Large.balance (hs : Large s m) (hu : u ≠ 0) (hn : ¬ IsUnit u)
    (h : ∀ z : ResidueField A, 0 < num (fibre s (red x) z) m 3 →
      Rate (fibre s (red x) z) m u c) : Balanced s x m := by
  have low : u^7 ∣ c := by
    by_contra hd
    have hh : 2*num s m 3 ≤ num s m 1 := by
      rw [← num_sum s m (red x) 3,← num_sum s m (red x) 1,Finset.mul_sum]
      refine Finset.sum_le_sum (fun z _ => ?_)
      by_cases hp : 0 < num (fibre s (red x) z) m 3
      · rcases h z hp with hj|hj|hj
        · exact hj.1.ge
        · exact (hd hj.2.dvd').elim
        exact (hd ((pow_dvd_pow u (by decide : 7 ≤ 8)).trans hj.2)).elim
      omega
    have := hs.lower
    have hh' := hs.light
    omega
  have high : ¬u^8 ∣ c := by
    intro hd
    apply (not_le_of_gt hs.twice)
    rw [← num_sum s m (red x) 3,← num_sum s m (red x) 2]
    refine Finset.sum_le_sum (fun z _ => ?_)
    by_cases hp : 0 < num (fibre s (red x) z) m 3
    · rcases h z hp with hj|hj|hj
      · exact (strict_power (k := 6) hu hn (low.trans hj.2.dvd)).elim
      · exact (strict_power (k := 7) hu hn (hd.trans hj.2.dvd)).elim
      exact hj.1
    omega
  intro z hp
  rcases h z hp with hj|hj|hj
  · exact (strict_power (k := 6) hu hn (low.trans hj.2.dvd)).elim
  · exact hj.1
  exact (high hj.2).elim

theorem Balanced.count (h : Balanced s x m) (hs : Large s m)
    (hp : ∀ i ∈ s, m i ≤ 3) : Shape s m 4 2 4 (num s m 0) := by
  have hd : 2 ∣ num s m 3 := by
    rw [← num_sum s m (red x) 3]
    apply Finset.dvd_sum
    intro z _
    by_cases hi : 0 < num (fibre s (red x) z) m 3
    · rw [(h z hi).triples]
    rw [Nat.eq_zero_of_not_pos hi]
    exact dvd_zero _
  have hh : num s m 3 ≤ num s m 1 ∧ num s m 3 ≤ 2*num s m 2 := by
    rw [← num_sum s m (red x) 3,← num_sum s m (red x) 1,← num_sum s m (red x) 2,Finset.mul_sum]
    constructor <;> apply Finset.sum_le_sum <;> intro z _ <;>
      by_cases hi : 0 < num (fibre s (red x) z) m 3
    · rw [(h z hi).triples,(h z hi).singles]
    · omega
    · rw [(h z hi).triples,(h z hi).doubles]; decide
    omega
  obtain ⟨hn,h₄,_,h₁,hr,_⟩ := hs
  exact ⟨hp,by omega,by omega,by omega,rfl⟩

theorem Patch.balance [CharP (ResidueField A) 5] (h : Patch s x m u) (l : Law s x m B)
    (hb : B.natDegree = 0) (hs : Large s m) (hu : u ∣ 5)
    (hn : ∀ z : ResidueField A, ¬ Large (fibre s (red x) z) m) : Balanced s x m := by
  obtain ⟨c,hc⟩ := l.square hb
  exact hs.balance h.ne (h.large_nonunit l hb hs)
    (fun z hp => h.rate l hb hs hu hc rfl hp (hn z))

theorem Patch.minimal [CharP (ResidueField A) 5] (h : Patch s x m u) (l : Law s x m B)
    (hb : B.natDegree = 0) (hs : Large s m) (hu : u ∣ 5) :
    ∃ t ⊆ s, ∃ y : ι → A, ∃ v E, Patch t y m v ∧ Law t y m E ∧ E.natDegree = 0 ∧
      v ∣ 5 ∧ Balanced t y m ∧ Shape t m 4 2 4 (num t m 0) ∧ (num t m 0 = 0 ∨ t = s) := by
  induction s using Finset.strongInductionOn generalizing x u B with
  | _ s ih =>
  by_cases hn : ∀ z : ResidueField A, ¬ Large (fibre s (red x) z) m
  · have hd := h.balance l hb hs hu hn
    exact ⟨s,Finset.Subset.refl _,x,u,B,h,l,hb,hu,hd,hd.count hs h.upper,.inr rfl⟩
  push Not at hn
  obtain ⟨z,hz⟩ := hn
  let t := fibre s (red x) z
  have ht : t ⊆ s := fibre_sub _ _ _
  have hp : 3 ≤ num t m 3 := hz.lower
  have hc : 1 < t.card := by
    have := counts (s := t) (fun j hj => h.upper j (ht hj))
    omega
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down (t := t) (z := z) rfl hc
  obtain ⟨r,E,g,hl⟩ := l.down (t := t) (z := z) rfl f (by omega)
  have hv : v ∣ 5 := (show v ∣ u by rw [he]; exact dvd_mul_left ..).trans hu
  have ht' : t ⊂ s := ⟨ht,fun h' => not_le_of_gt (h.spread.small z) (Finset.card_le_card h')⟩
  obtain ⟨r,hr,y',v',E',p',l',hb',hv',hh,hs',_⟩ := ih t ht' p hl ((g.degree f.ne).trans hb) hz hv
  have hg : num t m 0 = 0 := h.extra_alone hu rfl hc
  exact ⟨r,hr.trans ht,y',v',E',p',l',hb',hv',hh,hs',.inl
    (Nat.eq_zero_of_le_zero ((num_sub m hr 0).trans hg.le))⟩

end J2.Twenty345
