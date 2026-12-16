module

public import J2.FourClusters.Leibniz
public import J2.Residue.NextAmplitude

/-! # Transport of both variations through finite Weierstrass division -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


theorem deviation_low (h : Low P 9) (a b c d : K) (i : ℕ) :
    (deviation P a b c d i).natDegree ≤ 8 := by
  have ht (j : ℕ) := (show Bound (axis 1) P (↑(8:ℕ)) from h).horizontal_degree j
  have hb := ht 0
  rw [coeffX_zero] at hb
  unfold deviation
  split
  · exact (natDegree_sub_le ..).trans (max_le (ht _) ((act_le ..).trans hb))
  split
  · rw [eighth,← map_ofNat (C : K →+* K[X]) 2]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans (ht _)) ((act_le ..).trans (ht _))))
        ((act_le ..).trans hb))
  exact ht _

theorem act_monic (h : MonicY P 9) (b : K) :
    (act (-9*b) b (border P)).natDegree ≤ 8 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [act_coeff]
  by_cases he : j = 9
  · rw [he]; push_cast; ring
  rw [coeff_eq_zero_of_natDegree_lt (by rw [h.border_degree]; omega),mul_zero]

theorem deviation_monic (h : MonicY P 9) (hi : active i) (b d : K) :
    (deviation P (-9*b) b (-9*d) d i).natDegree ≤ 8 := by
  have ht (j : ℕ) (hj : 0 < j) : (coeffX P j).natDegree ≤ 8 := upper_below h (by decide) hj
  unfold deviation
  split
  · exact (natDegree_sub_le ..).trans (max_le (ht _ (by decide)) (act_monic h _))
  split
  · rw [eighth,← map_ofNat (C : K →+* K[X]) 2]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans (ht _ (by decide)))
        ((act_le ..).trans (ht _ (by decide))))) (act_monic h _))
  exact ht i hi.1

theorem unique_low (hd : f.natDegree = 9) (hg : g ≠ 0) (hv : g.natDegree = 0)
    (hl : L.natDegree ≤ 8) (he : L*g+f*M = 0) : L = 0 ∧ M = 0 := by
  have h : f ∣ L*g := ⟨-M,by linear_combination he⟩
  have hv' := eq_zero_of_dvd_of_natDegree_lt h (natDegree_mul_le.trans_lt (by omega))
  rw [hv',zero_add] at he
  exact ⟨(mul_eq_zero.mp hv').resolve_right hg,(mul_eq_zero.mp he).resolve_left
    (fun hz => by rw [hz,natDegree_zero] at hd; omega)⟩

theorem transfer (hP : Motion P a b c d) (hQ : Motion Q r b s d)
    (h : Piece P Q U R 9 N) (hn : 9 ≤ N) (hd : (border P).natDegree = 9) :
    Motion R (r-(a+9*b)) b (s-(c+9*d)) d := by
  obtain ⟨V,H,Z,T,_,he,hf⟩ := h.data
  have hp : x K^9 ∣ P-U*V :=
    (pow_dvd_pow _ hn).trans ⟨Z,by linear_combination he⟩
  have hq : x K^9 ∣ Q-(R*V+U*H) :=
    (pow_dvd_pow _ hn).trans ⟨T,by linear_combination hf⟩
  have h₀ := border_of_pad he (by omega)
  rw [map_mul] at h₀
  have hv : border V ≠ 0 := fun e => by rw [h₀,e,mul_zero,natDegree_zero] at hd; omega
  have hv' : (border V).natDegree = 0 := by
    rw [h₀,natDegree_mul h.monic.border_ne hv,h.monic.border_degree] at hd
    omega
  suffices ∀ n, Through U (-9*b) b (-9*d) d n ∧ Through V (a+9*b) b (c+9*d) d n ∧
      Through R (r-(a+9*b)) b (s-(c+9*d)) d n ∧ Through H (r+9*b) b (s+9*d) d n from
    (this 9).2.2.1.motion
  intro n
  induction n with
  | zero => repeat' first | constructor | (intro i h hi; omega)
  | succ i ih =>
    obtain ⟨hu,hw,hr,ht⟩ := ih
    have go (hi : active i) : deviation U (-9*b) b (-9*d) d i = 0 ∧
        deviation V (a+9*b) b (c+9*d) d i = 0 ∧
        deviation R (r-(a+9*b)) b (s-(c+9*d)) d i = 0 ∧
        deviation H (r+9*b) b (s+9*d) d i = 0 := by
      have h₁ := deviation_mul hu hw hi
      rw [show -9*b+(a+9*b) = a by ring,show -9*d+(c+9*d) = c by ring,
        ← deviation_congr hp hi,hP.deviation_eq hi] at h₁
      obtain ⟨eu,ev⟩ := unique_low h.monic.border_degree hv hv' (deviation_monic h.monic hi _ _) h₁.symm
      have h₂ := deviation_mul hr hw hi
      have h₃ := deviation_mul hu ht hi
      rw [sub_add_cancel,sub_add_cancel] at h₂
      rw [show -9*b+(r+9*b) = r by ring,show -9*d+(s+9*d) = s by ring] at h₃
      have h₄ := hQ.deviation_eq hi
      rw [deviation_congr hq hi,deviation_add,h₂,h₃,eu,ev,mul_zero,zero_mul,add_zero,zero_add] at h₄
      exact ⟨eu,ev,unique_low h.monic.border_degree hv hv' (deviation_low h.low _ _ _ _ i) h₄⟩
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      intro j hj he
      rcases (Nat.le_of_lt_succ he).eq_or_lt with rfl|hl
      · first | exact (go hj).1 | exact (go hj).2.1 | exact (go hj).2.2.1 | exact (go hj).2.2.2
      first | exact hu _ hj hl | exact hw _ hj hl | exact hr _ hj hl | exact ht _ hj hl

end J2.FourClusters
