module

public import J2.Orbit360.FifthAngle

/-! # Residue sum with a fixed root and one orbit of length five -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable [CharZero K] [IsAlgClosed K]

theorem fifth_roots (hz : z ≠ 0) : ∃ xs : List K, xs.length = 5 ∧ xs.Nodup ∧
    z ∈ xs ∧ ∀ u ∈ xs, u^5 = z^5 := by
  classical
  have hm : (X^5-C (z^5)).Monic := monic_X_pow_sub_C _ (by decide)
  have hs : (X^5-C (z^5)).Separable := separable_X_pow_sub_C _ (by norm_num) (pow_ne_zero _ hz)
  have hn := (nodup_roots_iff_of_splits hm.ne_zero (IsAlgClosed.splits _)).mpr hs
  refine ⟨(X^5-C (z^5)).roots.toFinset.toList,?_,Finset.nodup_toList _,?_,?_⟩
  · rw [Finset.length_toList,Multiset.toFinset_card_of_nodup hn,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    exact natDegree_X_pow_sub_C
  · rw [Finset.mem_toList,Multiset.mem_toFinset,mem_roots hm.ne_zero,IsRoot]
    simp
  intro u hu
  rwa [Finset.mem_toList,Multiset.mem_toFinset,mem_roots hm.ne_zero,IsRoot,
    eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hu

theorem fifth_sum (h : AtIndex P Q 18 256 7 0) (hf : f.Monic) (hd : f.natDegree = 6)
    (hn : a ≠ 0) (hp : border P = C a*f^3)
    (cp : Cover.Character 1 5 3 P) (cq : Cover.Character 1 5 4 Q)
    (h₀ : f.rootMultiplicity 0 = 1) (hz : z ≠ 0)
    (ho : ∀ u, u^5 = z^5 → f.rootMultiplicity u = 1) :
    ∃ x y, Value (center 0 P) (center 0 Q) 3 256 7 x ∧
      Value (center z P) (center z Q) 3 256 7 y ∧ x+5*y = 0 := by
  obtain ⟨xs,hx,hm,hz',hs⟩ := fifth_roots hz
  have hn' : (0::xs).Nodup :=
    List.nodup_cons.mpr ⟨fun he => pow_ne_zero _ hz ((hs 0 he).symm.trans (by simp)),hm⟩
  have ht (t : K) (hh : t ∈ 0::xs) : f.rootMultiplicity t = 1 := by
    rcases List.mem_cons.mp hh with rfl|hu
    · exact h₀
    exact ho _ (hs _ hu)
  obtain ⟨w,hw,hr⟩ := h.all_roots hp hn hf hd (by decide) (by decide) (by decide)
    hn' (by intro t h; rw [ht _ h]; decide) (by
      rw [List.map_congr_left ht,List.map_const',List.length_cons,hx]
      decide)
  have hh (t : K) (ht' : t ∈ xs) : Value (center t P) (center t Q) 3 256 7 (w t) := by
    simpa only [ho _ (hs _ ht')] using hr t (List.mem_cons_of_mem _ ht')
  have he : xs.map w = List.replicate xs.length (w z) := by
    rw [← List.map_const']
    exact List.map_congr_left (fun t h => (Cover.agree cp cq (by decide)
      (a := 1) (by decide) (by decide) (by decide) (by decide) hz (hs t h) (hh z hz') (hh t h)).symm)
  rw [List.map_cons,List.sum_cons,he,List.sum_replicate,hx,nsmul_eq_mul,Nat.cast_ofNat] at hw
  exact ⟨_,_,by simpa only [h₀] using hr 0 (by simp),hh z hz',hw⟩

theorem fifth (g : Chart P Q 3 4 18 7 6) (t : Tie P Q 3 4 6 14 5)
    (c : Cut 3 4 18 7 6 14 5 6 21) (s : Split P Q H 3 4 6 14 5)
    (h₀ : (col H).rootMultiplicity 0 = 1)
    (hz : z ≠ 0) (ho : ∀ u, u^5 = z^5 → (col H).rootMultiplicity u = 1)
    (hv : Value P Q 18 1024 21 0) : False := by
  obtain ⟨hm,hd,⟨α,hα,hA⟩,⟨β,hβ,hB⟩⟩ := s.normalized t
  obtain ⟨κ,hκ,hJ⟩ := Cluster.source g t c
  have hh := s.col_ne t.bp
  have h₁ := ho z rfl
  have he := hv.next (by decide) t.ap t.bp t.first t.second (j := 7) rfl (M := 256) (by decide)
  obtain ⟨u,v,hu,hv,hz'⟩ := fifth_sum he hm hd hα hA
    (t.first.focus_character_of_dvd t.bp (by decide) (by decide))
    (t.second.focus_character_of_dvd t.bp (by decide) (by decide))
    (by rw [GD.unit_order hh,h₀]) hz (fun u hu => by rw [GD.unit_order hh,ho u hu])
  have h₀' := contribution (g.child t c s 0 h₀ (by decide)) hA hB hJ
    ((GD.unit_order hh _).trans h₀) hu
  have h₁' := contribution (g.child t c s z h₁ (by decide)) hA hB hJ
    ((GD.unit_order hh _).trans h₁) hv
  have hc : GD.Supported 5 6 (col H) := fun _ => s.column_class t.coprime
  have hx := derivatives hm hd hc.unit hz
    ((rootMultiplicity_pos hm.ne_zero).mp (by rw [GD.unit_order hh,h₁]; decide))
  rw [hx] at h₁'
  have hu' : u = -5*v := by linear_combination hz'
  rw [hu'] at h₀'
  apply mul_ne_zero hκ (pow_ne_zero 2 hβ)
  linear_combination (25*h₀'+5*h₁')/12

end J2.Orbit360
