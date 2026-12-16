module

public import J2.TripleSixteen.Moments

/-! # Factoring the clock and retaining its normalized difference -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial GD GD.Triples

open scoped Classical

variable {K : Type*} [Field K] {A H L f S : K[X]} {xs : List K} {c : K} {n : ℕ}

/-- The three simple factors of the clock, with a polynomial primitive
of the normalized difference of the fifth and fourth powers. -/
structure Mother (n : ℕ) (A H L : K[X]) (c : K) : Prop where
  ma : A.Monic
  mh : H.Monic
  ml : L.Monic
  da : A.natDegree = n
  dh : H.natDegree + 3*n = 16
  dl : L.natDegree + 4 = 2*n
  cn : c ≠ 0
  clock : Relation A H L c

theorem factors [CharZero K] [IsAlgClosed K] (h : Clock 3 4 f S 1)
    (hf : f.Monic) (hd : f.natDegree = 16) (hn : xs.Nodup)
    (hx : ∀ z ∈ xs, f.rootMultiplicity z = 3) (hy : ∀ z ∉ xs, f.rootMultiplicity z ≤ 1) :
    ∃ H L : Polynomial K, ∃ b : K, H.Monic ∧ L.Monic ∧ H.natDegree + 3*xs.length = 16 ∧
      L.natDegree + 4 = 2*xs.length ∧ f = core xs ^ 3 * H ∧
      b ≠ 0 ∧ Relation (core xs) H L b := by
  obtain ⟨H,hm,hf',hr⟩ := split hf hn hx hy
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hs := rad_dvd hh.nz (L := unitLeading S) (fun _ hz => (hh.at_root hz).1)
  rw [hr] at hs
  obtain ⟨L,hL⟩ := hs
  have hLm := ((monic xs).mul hm).of_mul_monic_left
    (show (core xs * H * L).Monic by rw [← hL]; exact unit_monic h.nonzero)
  have ht := hd
  rw [hf',((monic xs).pow 3).natDegree_mul hm,natDegree_pow,GD.Triples.degree] at ht
  rw [hL] at hh
  have hs' : 1 < (core xs * H * L).natDegree := by
    rw [((monic xs).mul hm).natDegree_mul hLm,(monic xs).natDegree_mul hm,GD.Triples.degree]
    omega
  have h₉ := hh.degree (by omega) hs'
  rw [((monic xs).mul hm).natDegree_mul hLm,(monic xs).natDegree_mul hm,GD.Triples.degree] at h₉
  refine ⟨H,L,_,hm,hLm,by omega,by omega,hf',hh.source,?_⟩
  rw [hf'] at hh
  exact relation hh

theorem Mother.primitive [CharZero K] (h : Mother n A H L c) :
    ∃ D : K[X], D.natDegree+11 = 5*n ∧ A*derivative D-5*derivative A*D = L^3 := by
  have hm := (h.ma.pow 3).mul h.mh
  have hn := (h.ma.mul h.mh).mul h.ml
  have he := h.clock
  have hs : Clock 3 4 (A^3 * H) (A * H * L) c := by
    refine ⟨by decide,by decide,hm.ne_zero,h.cn,?_⟩
    rw [derivative_mul,derivative_pow,derivative_mul,derivative_mul]
    norm_num [map_ofNat]
    unfold Relation at he
    linear_combination (A^3*H)*he
  have ha := h.da
  have hh := h.dh
  have hl := h.dl
  have hd : (A*H*L).natDegree = 12 := by
    rw [(h.ma.mul h.mh).natDegree_mul h.ml,h.ma.natDegree_mul h.mh]
    omega
  obtain ⟨_,deg⟩ := hs.gap_degree hm hn
    (by rw [(h.ma.pow 3).natDegree_mul h.mh,natDegree_pow]; omega) (by omega)
  rw [hd,show (A*H*L)^4 - (A^3*H)^3 = -(A^4 * H^3 * (A^5-H*L^4)) by ring] at deg
  have hz : A^5 - H*L^4 ≠ 0 := by
    intro h₀
    rw [h₀,mul_zero,neg_zero,natDegree_zero] at deg
    contradiction
  rw [natDegree_neg,natDegree_mul ((h.ma.pow 4).mul (h.mh.pow 3)).ne_zero hz,
    (h.ma.pow 4).natDegree_mul (h.mh.pow 3),natDegree_pow,natDegree_pow] at deg
  refine ⟨C c⁻¹*(A^5-H*L^4),by rw [natDegree_C_mul (inv_ne_zero h.cn)]; omega,?_⟩
  rw [derivative_C_mul,derivative_sub,derivative_pow,derivative_mul,derivative_pow]
  norm_num [map_ofNat]
  have hc : C c⁻¹*C c = (1 : K[X]) := by rw [← map_mul,inv_mul_cancel₀ h.cn,map_one]
  unfold Relation at he
  linear_combination C c⁻¹*L^3*he + L^3*hc

end J2.TripleSixteen
