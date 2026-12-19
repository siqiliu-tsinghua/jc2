module

public import J2.ThreeEightyNine.EightNumerator

/-! # Localized polynomial moments through the fifth row -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel Octuple

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {k j : ℕ} {z v : K}

open scoped Classical

namespace Three

theorem gather (g : Three P Q R T f J p n) (G : K[X]) (hk : k ≤ 5) :
    ∃ w : K → K, row T k G = ∑ i ∈ group f 8, w i ∧
      ∀ i ∈ group f 8, Value (center i P) (center i (vertical G*Q)) 16 30 k (w i) := by
  obtain ⟨H,⟨D,t,rfl⟩,he⟩ := read_row g.rows k G
  rw [slice_coeff] at he
  have h := g.toBoard.toFace
  have h0 := g.base
  have hm := g.low
  have hz : f.IsRoot 0 := by
    by_contra h'
    rw [rootMultiplicity_eq_zero h'] at h0
    contradiction
  have hs : (0 :: (group f 8).toList).Nodup := by
    simp [Finset.nodup_toList,mem_group (by decide : 0 < 8),h0]
  have hp (i) (hi : i ∈ (group f 8).toList) : f.rootMultiplicity i = 8 :=
    (mem_group (by decide : 0 < 8)).mp (Finset.mem_toList.mp hi)
  have hh (i) (hpi : 0 < f.rootMultiplicity i) (hr : i ∉ (group f 8).toList) :
      Silent P (vertical G*Q) 2 (f.rootMultiplicity i) 30 k i := by
    rw [Finset.mem_toList,mem_group (by decide : 0 < 8)] at hr
    have h₁ := (hm i).resolve_right hr
    rw [show f.rootMultiplicity i = 1 by omega]
    rintro x ⟨B,Z,ht,he,hx⟩
    by_contra hn
    have := ht.power_weight (by decide) he (by omega : k+2*6 < 30) (hx.trans_ne hn)
      ((h.source.multiple _).centered i) (by decide)
    omega
  obtain ⟨w,hw,hw'⟩ := t.gather (show border P = f^2 from h.first) h.monic h.degree hz (by decide) (by omega)
    hs (by intro i h₁; rw [hp i h₁]; decide) hh
  refine ⟨w,?_,?_⟩
  · rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at hw
    rw [← he]
    exact hw.symm
  intro i hi
  have hi' := Finset.mem_toList.mpr hi
  simpa only [hp i hi'] using hw' i hi'

theorem weighted (g : Three P Q R T f J p n)
    (hz : f.rootMultiplicity z = 8) (G : K[X]) (hj : j ≤ 8)
    (hv : Value (center z P) (center z (vertical ((X-C z)^j*G)*Q)) 16 30 k v) :
    ∃ a : K, (3*k < 9+j → v = 0) ∧ (3*k = 9+j → v = a) ∧
      Trace (initialCol (center z P) 1 3 16) (initialCol (center z Q) 1 3 24)
        (G.eval z) j a := by
  obtain ⟨F,hF,hn⟩ := order_factor g.monic.ne_zero z
  rw [hz] at hF
  have h := g.toBoard.toFace
  have hc := h.chart hz (by decide)
  have ht := Eightfold.tie hc
  have hform := ht.endForm hc .refl h.first h.second (h.centered z) hF
    (d:=1) (by decide) (by decide) (by decide)
  obtain ⟨B,D,hD,hB,hd⟩ := hv
  have cz : center (0:K) = AlgHom.id K (Plane K) := by
    ext r; fin_cases r <;> simp [center]
  have ht' : Tie (center 0 (center z P)) (center 0 (center z Q)) 2 3 8 1 3 := by rwa [cz]
  have he : (initialCol (center 0 (center z P)) 1 3 16).natDegree = 16 := by
    rw [cz]; exact hform.da
  rw [map_mul (vertical (K:=K)),map_pow,map_sub,vertical_X,vertical_C,mul_assoc,map_mul,map_pow,
    show center z (y K-MvPolynomial.C z) = y K by
      rw [center,map_sub,subst_y,subst_C,add_sub_cancel_right],map_mul] at hD
  obtain ⟨a,ha,htr⟩ := Octuple.read_at ht' he hj (G:=center z (vertical G)) (D:=B)
    (g:=slice D 15) (by rw [map_zero,sub_zero]; exact ⟨D,hD,rfl⟩) (by rwa [map_zero,sub_zero])
  rw [cz,AlgHom.id_apply,AlgHom.id_apply,border_center,border_vertical,eval_comp,eval_add,
    eval_X,eval_C,zero_add] at htr
  rw [← hd,← slice_coeff,← coeff_expand_mul (by decide : 0 < 3),mul_comm k 3]
  refine ⟨a,?_,fun hh => hh.symm ▸ ha.coeff,htr⟩
  intro hh
  obtain ⟨S,hS,_⟩ := ha
  rw [hS]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ hh

theorem local_value (g : Three P Q R T f J p n) (G : K[X]) {r : ℕ} (hr : r ≤ 2)
    (hz : z ∈ group f 8)
    (hg : ∀ w ∈ group f 8, w ≠ z → (X-C w)^(1+3*r) ∣ G) :
    Value (center z P) (center z (vertical G*Q)) 16 30 (3+r) (row T (3+r) G) := by
  obtain ⟨w,hw,hh⟩ := g.gather G (show 3+r ≤ 5 by omega)
  rw [hw,Finset.sum_eq_single_of_mem z hz]
  · exact hh z hz
  intro u hu hne
  obtain ⟨D,hD⟩ := hg u hu hne
  have hv := hh u hu
  rw [hD] at hv
  obtain ⟨_,hs,_⟩ := g.weighted ((mem_group (by decide : 0 < 8)).mp hu)
    D (by omega : 1+3*r ≤ 8) hv
  exact hs (by omega)

theorem zero_row (g : Three P Q R T f J p n) {G : K[X]} {r : ℕ} (hr : r ≤ 2)
    (hg : ∀ w ∈ group f 8, (X-C w)^(1+3*r) ∣ G) :
    row T (3+r) G = 0 := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (group f 8).card by rw [g.sites]; decide)
  have hv := g.local_value G hr hz (fun w hw _ => hg w hw)
  obtain ⟨D,hD⟩ := hg z hz
  rw [hD] at hv
  obtain ⟨_,hs,_⟩ := g.weighted ((mem_group (by decide : 0 < 8)).mp hz)
    D (by omega : 1+3*r ≤ 8) hv
  rw [hD]
  exact hs (by omega)

end Three

end J2.ThreeEightyNine.Eights
