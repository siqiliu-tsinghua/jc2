module

public import J2.ThreeEightyNine.TwoDivide

/-! # Preparing cubic and quartic tests on all three charts -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {d e : K} {M F L H : K[X]} {B D : Plane K} {l r : ℕ}

structure Prepared (A c e : K) (i : ℕ) (G : Plane K) (H : K[X]) : Prop where
  jet : ∃ U V, Jet K (i+2) G H U V
  raised : Raised A c e (i+1) G
  order : x K^i ∣ zoom 1 1 G

omit [CharZero K] [IsAlgClosed K] in
theorem prepare_cubic (A c e : K) (hf : F.Monic) (hd : F.natDegree = 3) :
    ∃ G, Prepared A c e 1 G F := by
  obtain ⟨h₁,h₂⟩ := quad_degree c e
  obtain ⟨b,D,hl,he⟩ := linear_division hf h₁ (by omega) (by omega)
  have hD : D.natDegree ≤ 1 := by omega
  refine ⟨outerQuad A c e*line2 b + x K^2*pack 1 D,⟨?_,?_,?_⟩⟩
  · rw [he]
    have h := ((outer_jet A c e).mul (Jet.line b)).add ((jet_x K 2).mul (Jet.top hD))
    simp only [one_mul] at h
    exact ⟨_,_,h⟩
  · intro z d hz h'
    rw [map_add,map_mul (side z c d) (x K^2),map_pow,show side z c d (x K) = x K from subst_x _ _]
    have ht := ((outer_raised A c e).right (line2 b)).low (by decide : 2 ≤ 3) z d hz h'
    exact ht.add ((Van.pure 2).right _)
  · rw [map_add,map_mul,map_mul]
    apply dvd_add
    · apply dvd_mul_of_dvd_right
      refine ⟨y K-MvPolynomial.C b,?_⟩
      simp [zoom,line2]; ring
    · apply dvd_mul_of_dvd_left
      simp only [map_pow,zoom,subst_x,pow_one]
      exact dvd_pow_self _ (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem prepare_quartic (hd : M.natDegree = 2) (hl : H.natDegree ≤ 1)
    (he : M*quad c e = F*(X-C b)+H) (A : K) :
    ∃ G, Prepared A c e 2 G (F*(X-C b)) ∧ Covered M 2 G := by
  have hc := (Covered.pack_left hd.le (outerQuad A c e)).correct hl
  refine ⟨_,⟨?_,?_,hc.order⟩,hc⟩
  · have ht := ((Jet.top hd.le).mul (outer_jet A c e)).sub ((jet_x K 3).mul (Jet.top hl))
    rw [he,one_mul,add_sub_cancel_right] at ht
    exact ⟨_,_,ht⟩
  intro z d hz h'
  rw [map_sub,map_mul (side z c d) (x K^(2+1)),map_pow,show side z c d (x K) = x K from subst_x _ _]
  have ht := (outer_raised A c e).right (pack 2 M) z d hz h'
  rw [mul_comm] at ht
  exact ht.sub ((Van.pure 3).right _)

end J2.ThreeEightyNine.Eights
