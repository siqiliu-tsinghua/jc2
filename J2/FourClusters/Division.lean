module

public import J2.FourClusters.Lift
public import J2.Coefficients.Cone

/-! # The constant remainder and two cubic remainders after division by the quartic -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

theorem Band.unpad {d : ℤ} (h : Band (x K^n*P) d) : Band P (d-n) := by
  refine ⟨by simpa only [mul_one] using h.bound.unpad_dir,?_⟩
  intro e he
  have hv : entry (x K^n*P) (e 0+n) (e 1) ≠ 0 := by
    rw [entry_pad,entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp he
  have ht := (h.bound_grid hv).2
  push_cast at ht ⊢
  omega

theorem Band.constant (h : Band P 0) : P = MvPolynomial.C (entry P 0 0) := by
  apply slice_ext
  intro j
  ext i
  rw [← along_C,slice_along,slice_coeff]
  by_cases he : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := he
    simp
  have hv : entry P i j = 0 := by
    by_contra hn
    have := h.bound_grid hn
    omega
  rw [hv]
  split
  · rw [coeff_C,ite_eq_right (by omega)]
  exact (coeff_zero _).symm

theorem Lifted.sep (l : Lifted U ζ η) (h : Family P Q J ξ ζ μ) :
    Function.Injective (fun i => (η i).eval 0) := by
  simpa only [l.zero h] using (show Function.Injective (fun i => ξ i) from h.inj)

theorem Lifted.p48 (l : Lifted U ζ η) (h : Family P Q J ξ ζ μ) (i : Fin 4) :
    X^48 ∣ atCurve (η i) P := by
  obtain ⟨_,_,_,_,he⟩ := (h.points i).jet
  exact (he _ (l.close i)).1

theorem Lifted.q61 (l : Lifted U ζ η) (h : Family P Q J ξ ζ μ) (i : Fin 4) :
    X^61 ∣ atCurve (η i) Q := by
  obtain ⟨_,_,_,_,he⟩ := (h.points i).jet
  exact ((he _ (l.close i)).2.2.lower (by decide : 61 ≤ 64)).dvd (dvd_mul_right _ _)

theorem Lifted.h41 (l : Lifted U ζ η) (q : Quartic U ζ μ) (h : Family P Q J ξ ζ μ)
    (hp : P = U*H+x K^48*MvPolynomial.C c) (i : Fin 4) :
    X^41 ∣ atCurve (η i) H := by
  obtain ⟨_,_,_,_,he⟩ := (h.points i).jet
  have hd := ((he _ (l.close i)).2.1.lower (by decide : 41 ≤ 44)).dvd (dvd_mul_right _ _)
  have hv := at_zero (q.slope i) (by decide)
  rw [eval_mul,eval_C] at hv
  have hn : (atCurve (η i) (pderiv 1 U)).eval 0 ≠ 0 :=
    (at_zero (congr_curve (l.close i) _) (by decide)).trans_ne
      (left_ne_zero_of_mul (hv.trans_ne h.mass_ne))
  apply (GD.xpow_cancel hn).mp
  rw [hp] at hd
  simp only [map_add,MvPolynomial.pderiv_mul] at hd
  simp [x] at hd
  exact (dvd_add_left (dvd_mul_of_dvd_left ((pow_dvd_pow X
    (by decide : 41 ≤ 64)).trans (l.root i)) _)).mp hd

theorem Lifted.remainder (l : Lifted U ζ η) (h : Family P Q J ξ ζ μ)
    (hv : ∀ i, X^n ∣ atCurve (η i) T) (hn : n ≤ 64) (he : T = U*H+R) (hr : Low R 4) :
    x K^n ∣ R := by
  apply interpolate (l.sep h) hr
  intro i
  have ht := hv i
  rw [he,map_add,map_mul] at ht
  exact (dvd_add_right (dvd_mul_of_dvd_left ((pow_dvd_pow X hn).trans (l.root i)) _)).mp ht

theorem Lifted.first (l : Lifted U ζ η) (q : Quartic U ζ μ) (h : Family P Q J ξ ζ μ)
    (hp : Band P 48) : ∃ H c, P = U*H+x K^48*MvPolynomial.C c ∧ Band H 44 := by
  obtain ⟨H,R,he,hr,hh,hR⟩ := q.band.divide q.monic (by decide) hp
  obtain ⟨S,rfl⟩ := l.remainder h (l.p48 h) (by decide) he hr
  have hs : Band S 0 := hR.unpad
  exact ⟨H,_,by rw [he,hs.constant],hh⟩

theorem Lifted.cubic (l : Lifted U ζ η) (q : Quartic U ζ μ) (h : Family P Q J ξ ζ μ)
    (ht : Band T (n+3)) (hv : ∀ i, X^n ∣ atCurve (η i) T) (hn : n ≤ 64) :
    ∃ L R, T = U*L+x K^n*R ∧ Band L (n+3-4) ∧ Band R 3 := by
  obtain ⟨L,R,he,hr,hh,hR⟩ := q.band.divide q.monic (by decide) ht
  obtain ⟨S,rfl⟩ := l.remainder h hv hn he hr
  exact ⟨L,S,he,hh,by simpa only [add_sub_cancel_left] using hR.unpad⟩

end J2.FourClusters
