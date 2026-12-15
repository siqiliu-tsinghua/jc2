module

public import J2.GD.Jet.Orbit
public import J2.GD.Jet.Moments

/-! # A quotient of the orbit polynomial part by the distinct representatives -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {m n p e k : ℕ} {f S L : Polynomial K} {c : K}

/-- Removing the distinct representatives from the polynomial part always
gives a smaller jet. The new base need not have simple roots. -/
theorem Orbits.radical_jet {r : ℕ} {F : Polynomial K}
    (ho : Orbits f L p e) (h : Clock m n f S c)
    (hp : 1 < p) (hl : 0 < L.natDegree) (hm : L.Monic)
    (hk : 0 < k) (hr : m*f.natDegree = n*(1+p*k))
    (hf : F.eval 0 = 1) (he : L.reverse^m = (rad L).reverse^n*F^r) :
    ∃ T : Polynomial K, Jet r n k F T ∧ T.natDegree ≤ k-(rad L).natDegree := by
  obtain ⟨κ,hκ⟩ := orbit_part_exists ho hp hl h.den hr
  obtain ⟨t,_,ht⟩ := (hκ.divides ho hp hl hk h.pos h.source).mp ⟨S,h⟩
  have hm' := rad_monic L
  obtain ⟨G,hG⟩ := ht
  obtain ⟨h₁,h₂⟩ := hκ.data ho.pp
  have h₃ := h₁.sub_of_left (degree_lt_degree (show (C t).natDegree < κ.natDegree by
    rw [natDegree_C,h₂]; exact hk))
  have h₄ : (κ-C t).natDegree = k := by rw [natDegree_sub_C,h₂]
  have hv := (reverse_constant h₂ h₄).mpr
    (show κ-C (κ.eval 0-(κ-C t).eval 0) = κ-C t by rw [eval_sub,eval_C,sub_sub_cancel])
  rw [hG] at h₃ h₄ hv
  have hg := hm'.of_mul_monic_left h₃
  rw [hm'.natDegree_mul hg] at h₄
  rw [reverse_mul_of_domain] at hv
  have ht₀ := ((hκ.jet ho hm).lower (Nat.le_succ k)).compare
    (show ((rad L).reverse*G.reverse).eval 0 = 1 by rw [eval_mul,reverse_origin hm',reverse_origin hg,mul_one])
  have he' := (ht₀.mpr (dvd_sub_comm.mp hv)).agree
  refine ⟨G.reverse,⟨h.den,hf,reverse_origin hg,?_⟩,
    (reverse_natDegree_le G).trans (by omega)⟩
  rw [mul_pow,he,← mul_sub] at he'
  exact (xpow_cancel (by rw [eval_pow,reverse_origin hm',one_pow]; exact one_ne_zero)).mp he'

/-- When the polynomial of orbit representatives is squarefree, the
polynomial part differs from a multiple of it by a constant. Division
therefore lowers the fractional exponent by one through order k−1. -/
theorem Orbits.squarefree_jet (ho : Orbits f L p e) (h : Clock m n f S c)
    (hp : 1 < p) (hl : 0 < L.natDegree) (hm : L.Monic) (hs : L.Separable)
    (hk : 0 < k) (hr : m*f.natDegree = n*(1+p*k)) (hn : n ≤ m) :
    ∃ T : Polynomial K, Jet (m-n) n k L.reverse T ∧ T.natDegree ≤ k-L.natDegree := by
  classical
  have hu : rad L = L := by
    symm
    refine eq_of_monic_of_dvd_of_natDegree_le (rad_monic L) hm (rad_dvd ho.ne (fun _ => id)) ?_
    have hd := (nodup_roots_iff_of_splits ho.ne (IsAlgClosed.splits _)).mpr hs
    rw [rad_degree,Multiset.toFinset_card_of_nodup hd,← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  have he : L.reverse^m = (rad L).reverse^n*L.reverse^(m-n) := by
    rw [hu,← pow_add,Nat.add_sub_of_le hn]
  simpa only [hu] using ho.radical_jet h hp hl hm hk hr (reverse_origin hm) he

end J2
