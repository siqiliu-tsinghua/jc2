module

public import J2.Small360.Shift
public import J2.Minors.AtNode

/-! # Exact amplitudes at the terminal double and triple angles -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V G W R : Plane K}
  {z J u t c w d q : K} {f g L p : K[X]} {v i j a b m n k l : ℕ}
open Minors

theorem amp_exists {A : K[X]} (ha : 0 < A.natDegree) (B : K[X]) :
    ∃ t : K, Amplitude A B t := by
  have hn : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ha)
  have he := EuclideanDomain.mod_add_div B A
  exact ⟨_,B%A,natDegree_mod_lt _ ha.ne',(div_mul_cancel₀ _ hn).symm,
    B/A,(sub_eq_iff_eq_add'.mpr he.symm)⟩

variable [CharZero K] [IsAlgClosed K]
namespace Child
variable (h : Child P Q f u J v)
include h

theorem angle (hz : f.rootMultiplicity z = k) (hk : k = 2 ∨ k = 3)
    (hc : a.Coprime b) (he : b*((2+3)*(5*v)-4*v) = a*((2+3)*k-1))
    (hd : b*(5*v) = a*k+m) (hn : 0 < m)
    (hi : b*i+a*(2*k-1) = a*(3*k)) (ht : a*(2*k)+(a*(3*k)+1) ≤ b*128) :
    ∃ A B w, EndForm 2 3 k b A B (u*amplitude f k z) ((b:K)*J/m) ∧
      Amplitude A B w ∧
      ∀ {G : Plane K} {t : K},
        Value (center z P) (center z (G*Q)) (2*k) 128 i t → t = (border G).eval z*w := by
  have hh := h.chart hz (by omega)
  obtain ⟨U,V,path,g,t⟩ := hh.forced (terminal h.index hk) hc he
  obtain ⟨α,T,hT⟩ := path.carry
  obtain ⟨F,hf,_,hF⟩ := h.factor hz
  have hh' : b*((2+3)*(5*v)-4*v)+a = a*(2*k+3*k) := by
    rw [he,← Nat.mul_succ,show ((2+3)*k-1).succ = 2*k+3*k by omega]
  have ha := t.endForm g path h.first h.second (h.centered z) hf hd hn hh'
  rw [hF] at ha
  obtain ⟨w,hw⟩ := amp_exists (ha.da.symm ▸ (show 0 < 2*k by omega)) (initialCol V a b (3*k))
  refine ⟨_,_,w,ha,hw,?_⟩
  intro G w' hv
  obtain ⟨R,hR,h₅,hdv⟩ := hT.leading hv (by omega) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) (by omega) (by omega) ha.da
  rw [test_border t.ap t.bp] at hdv
  exact (Amplitude.of_lead ha.da (by omega) hR h₅ hdv).unique (hw.scale _)

theorem triple (hz : f.rootMultiplicity z = 3) :
    ∃ w : K, 196*w^7*(u*amplitude f 3 z)^3 = 3*(2*J/(v:K))^2 ∧
      ∀ {G : Plane K} {t : K},
        Value (center z P) (center z (G*Q)) 6 128 (6*v) t → t = (border G).eval z*w := by
  obtain ⟨F,_,hF,ht⟩ := h.factor hz
  have hu := ht ▸ hF
  rcases h.index with rfl|rfl|rfl
  · obtain ⟨A,B,w,ha,hw,hv⟩ := h.angle hz (.inr rfl)
      (a := 3) (b := 2) (m := 1) (i := 6) (by decide) rfl rfl (by decide) rfl (by decide)
    refine ⟨w,?_,hv⟩
    simpa using triple_law ha hu (by simp [h.jn]) (.inr rfl) hw
  · obtain ⟨A,B,w,ha,hw,hv⟩ := h.angle hz (.inr rfl)
      (a := 3) (b := 1) (m := 1) (i := 12) (by decide) rfl rfl (by decide) rfl (by decide)
    refine ⟨w,?_,hv⟩
    simpa using triple_law ha hu (by simp [h.jn]) (.inl rfl) hw
  obtain ⟨A,B,w,ha,hw,hv⟩ := h.angle hz (.inr rfl)
    (a := 9) (b := 2) (m := 3) (i := 18) (by decide) rfl rfl (by decide) rfl (by decide)
  exact ⟨w,triple_law ha hu (by norm_num [h.jn]) (.inr rfl) hw,hv⟩

theorem double (hz : f.rootMultiplicity z = 2) :
    ∃ w : K, 9*w^3*(u*amplitude f 2 z)^2 = -(3*J/(v:K)) ∧
      ∀ {G : Plane K} {t : K},
        Value (center z P) (center z (G*Q)) 4 128 (7*v) t → t = (border G).eval z*w := by
  obtain ⟨F,_,hF,ht⟩ := h.factor hz
  have hu := ht ▸ hF
  rcases h.index with rfl|rfl|rfl
  · obtain ⟨A,B,w,ha,hw,hv⟩ := h.angle hz (.inl rfl)
      (a := 7) (b := 3) (m := 1) (i := 7) (by decide) rfl rfl (by decide) rfl (by decide)
    obtain ⟨R,hR,h₃,hv'⟩ := amp_term hw (m := 4) ha.da
    exact ⟨w,by simpa using ha.double hu hR h₃ hv',hv⟩
  · obtain ⟨A,B,w,ha,hw,hv⟩ := h.angle hz (.inl rfl)
      (a := 14) (b := 3) (m := 2) (i := 14) (by decide) rfl rfl (by decide) rfl (by decide)
    obtain ⟨R,hR,h₃,hv'⟩ := amp_term hw (m := 4) ha.da
    exact ⟨w,ha.double hu hR h₃ hv',hv⟩
  obtain ⟨A,B,w,ha,hw,hv⟩ := h.angle hz (.inl rfl)
    (a := 7) (b := 1) (m := 1) (i := 21) (by decide) rfl rfl (by decide) rfl (by decide)
  obtain ⟨R,hR,h₃,hv'⟩ := amp_term hw (m := 4) ha.da
  exact ⟨w,by simpa using Poles.Square.integer_double ha hu hR h₃ hv',hv⟩

end Child

end J2.Small360
