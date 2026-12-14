module

public import J2.TwoFiftyTwo.Twenty.Stage
public import J2.Seven.Entry
public import J2.Residue.Multiplier
public import J2.Residue.Two
public import J2.Residue.RootSum

/-! # Two residues at opposite sevenfold centers -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] {P Q R H : Plane K} {z b J : K}
  {f L : Polynomial K} {a v w : K}

theorem compare {A B R S : Polynomial K} {n : ℕ}
    (hb : B.natDegree = n) (hn : 0 < n) (hr : R.degree < n) (hs : S.degree < n)
    (hr₀ : R.coeff (n-1) = v*B.coeff n) (hs₀ : S.coeff (n-1) = w*B.coeff n)
    (hd : B ∣ A-R) (hd' : B ∣ C a*A-S) : w = a*v := by
  have hh : B ∣ S-C a*R := by
    convert dvd_sub (dvd_mul_of_dvd_right hd (C a)) hd' using 1
    ring
  have hn' : B ≠ 0 := ne_zero_of_natDegree_gt (hn.trans_eq hb.symm)
  have he : S = C a*R := by
    by_contra h
    have hl := degree_le_of_dvd hh (sub_ne_zero.mpr h)
    rw [degree_eq_natDegree hn',hb] at hl
    have hp : (C a*R).degree < n := by
      by_cases ha : a = 0
      · simp [ha]
      rwa [degree_C_mul ha]
    exact (not_lt_of_ge (hl.trans (degree_sub_le _ _))) (max_lt hs hp)
  have hc : B.coeff n ≠ 0 := by
    rw [← hb]
    exact leadingCoeff_ne_zero.mpr hn'
  apply mul_right_cancel₀ hc
  rw [← hs₀,he,coeff_C_mul,hr₀,mul_assoc]

variable [CharZero K] [IsAlgClosed K]

theorem Stage.local_moment (h : Stage P Q z b f) (ha : a = b ∨ a = -b)
    (hv : Value (center a (left P)) (center a (right Q)) 14 32 4 v)
    (hw : Value (center a (left P)) (center a (y K*right Q)) 14 32 4 w) :
    v ≠ 0 ∧ w = a*v := by
  have hh := h.child a ha
  have t := HundredEight.seven_chart hh
  have hd : (initialCol (center a (left P)) 1 2 14).natDegree = 14 :=
    NinetyNine.degree_at_slope (by decide : 0 < 2) hh.first (by simpa using t.first)
  obtain ⟨R,hr,hr',hR⟩ := hv.leading (by decide) t.ap t.bp t.first t.second rfl (by decide) hd
  have hc : Carry (center a (left P)) (center a (right Q)) (center a (left P))
      (center a (right Q)) 0 0 := by
    intro G m N i v _ hh'
    simpa using hh'
  obtain ⟨S,hs,hs',hS⟩ := hc.leading hw (by decide) t.ap t.bp t.first t.second (d := 0)
    (W := MvPolynomial.C a+x K*y K) (by simp [test,zoom]) rfl (by decide) hd
  rw [map_add,map_mul,border_C,border_x,zero_mul,add_zero] at hS
  exact ⟨fun he => Seven.no_vanish_chart hh (by rw [he] at hv; exact hv),
    compare hd (by decide) hr hs hr' hs' hR hS⟩

theorem Stage.pair_sum {G : Plane K} (h : Stage P Q z b f) (hz : z ≠ 0)
    (hg : right Q ∣ G) (hv : AtIndex (left P) G (2*20) 32 4 v) :
    ∃ p q, Value (center b (left P)) (center b G) 14 32 4 p ∧
      Value (center (-b) (left P)) (center (-b) G) 14 32 4 q ∧ v = p+q := by
  classical
  have ht : border (left P) = C ((z^4)^2)*f^2 := by rw [h.first,mul_pow,← map_pow]
  obtain ⟨w,he,hw⟩ := hv.root_sum ht (pow_ne_zero _ (pow_ne_zero _ hz))
    h.monic h.degree (by decide) (by decide) (by decide)
  have hj : PowerSource (left P) G 8 12 3 := ⟨right Q,12,1,by simpa,rfl,h.source⟩
  have hb : b ≠ -b := fun he => h.nz (by linear_combination he/2)
  have h₁ : 0 < f.rootMultiplicity b := by rw [h.pole]; decide
  have h₂ : 0 < f.rootMultiplicity (-b) := by rw [h.other]; decide
  have hp := hw b ((rootMultiplicity_pos h.monic.ne_zero).mp h₁)
  have hq := hw (-b) ((rootMultiplicity_pos h.monic.ne_zero).mp h₂)
  rw [h.pole] at hp
  rw [h.other] at hq
  refine ⟨_,_,hp,hq,?_⟩
  have hs : ({b,-b} : Finset K) ⊆ f.roots.toFinset := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    apply (GD.root_mem h.monic.ne_zero).mpr
    rcases ha with rfl|rfl <;> assumption
  have he' : (∑ a ∈ ({b,-b} : Finset K), w a) = v := by
    refine Eq.trans (Finset.sum_subset hs ?_) he
    intro a ha ha'
    have hn := (GD.root_mem h.monic.ne_zero).mp ha
    have hh := hw a ((rootMultiplicity_pos h.monic.ne_zero).mp hn)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha'
    rw [h.light a ha'.1 ha'.2 hn] at hh
    obtain ⟨B,T,hh,hB,hT⟩ := hh
    rw [← hT]
    by_contra hc
    exact absurd (hh.power_weight (by decide) hB (by decide) hc (hj.centered a) (by decide))
      (by decide)
  simpa [hb] using he'.symm

theorem Stage.distinguish (h : Stage P Q z b f) (hz : z ≠ 0)
    (hv : AtIndex (left P) (right Q) (2*20) 32 4 0)
    (hw : AtIndex (left P) (y K*right Q) (2*20) 32 4 w) :
    w ≠ 0 := by
  obtain ⟨p,q,hp,hq,he₁⟩ := h.pair_sum hz dvd_rfl hv
  obtain ⟨r,s,hr,hs,he₂⟩ := h.pair_sum hz (dvd_mul_left _ _) hw
  obtain ⟨hn,h₁⟩ := h.local_moment (.inl rfl) hp hr
  obtain ⟨_,h₂⟩ := h.local_moment (.inr rfl) hq hs
  intro h₀
  apply mul_ne_zero h.nz hn
  linear_combination (h₀-he₂-h₁-h₂-b*he₁)/2

end J2.TwoFiftyTwo.Twenty
