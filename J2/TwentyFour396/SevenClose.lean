module

public import J2.TwentyFour396.SevenCharts

/-! # The boundary and three variations cannot occur on the same plate -/

@[expose] public section
namespace J2.TwentyFour396
open Polynomial Check Check.Packed

variable {K : Type*} [Field K] {F G Y : K[X]}

namespace Seven

private theorem known {σ : ℕ → K} {y : ℕ → K} {x : Fin 6 → K} {t z : K}
    (hs : σ = assign y t z x)
    (hy : ∀ i, 0 < i → i < 6 → Check.eval σ (digits 3 64 (cube i)) = y i) :
    Knows σ 3 data := by
  subst σ
  intro r hr
  simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [value_prime _ (by decide)]
    rfl
  all_goals
    rw [unpack_cons,value_one,one_mul,hy _ (by decide) (by decide),
      show Check.eval (assign y t z x) (unpack 3 []) = 0 from rfl,add_zero,value_prime _ (by decide)]
    rfl

theorem exclude [CharP K 43] (h : Plate F G Y) (h₁ : F.coeff 1 = 1) (e : Limit Y) :
    False := by
  obtain ⟨x,z,u,hx,hzu,hl⟩ := e
  let σ := assign Y.coeff (F.coeff 2) z x
  obtain ⟨he,hy⟩ := parameter (σ := σ) h h₁ rfl
  have hk : Knows σ 3 data := known (show σ = assign Y.coeff (F.coeff 2) z x from rfl) hy
  have hr (Z U : ℕ) (hz : value σ Z = z) (hu : value σ U = u) :
      Relations σ 3 (equations Z U) :=
    hk.rows (by decide) (system_ok hl hz hu) _
  have hh : ∀ m ∈ [19,23,29,31,37,41], value σ m = 0 := by
    rcases hzu with rfl|⟨rfl,rfl⟩
    · exact finite (hr 2 1 (by rw [value_prime _ (by decide)]; rfl) (value_one _)) he
    · exact infinite (hr 1 43 (value_one _) (by rw [value_prime _ (by decide)]; rfl)) he
  apply hx
  funext i
  fin_cases i
  · have hw := hh 19 (by decide)
    rw [value_prime _ (by decide)] at hw
    exact hw
  · have hw := hh 23 (by decide)
    rw [value_prime _ (by decide)] at hw
    exact hw
  · have hw := hh 29 (by decide)
    rw [value_prime _ (by decide)] at hw
    exact hw
  · have hw := hh 31 (by decide)
    rw [value_prime _ (by decide)] at hw
    exact hw
  · have hw := hh 37 (by decide)
    rw [value_prime _ (by decide)] at hw
    exact hw
  · have hw := hh 41 (by decide)
    rw [value_prime _ (by decide)] at hw
    exact hw

end Seven

open Good IsLocalRing

variable {p q r : ℕ → K[X]} {h d l v b k w : K} {O : ValuationSubring K}

theorem Layers.exclude [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 43]
    (t : Layers p q b h k) (u : Cubic p r) (e : Boundary r b h d l v)
    (hb : Red O b 14) : False := by
  obtain ⟨_,_,_,ht,h₁,he⟩ := t.specialize u e hb fun _ _ _ H => H.first
  exact Seven.exclude ht h₁ he

theorem red_inverse [CharP (ResidueField O) 43] (hw : Red O w 4) :
    Red O (1-w)⁻¹ 14 := by
  have hn : (1:ResidueField O)-4 ≠ 0 := by
    intro he
    apply nz43 (K:=ResidueField O) 3 (by decide)
    linear_combination -he
  have hp : (43:ResidueField O) = 0 := by exact_mod_cast CharP.cast_eq_zero _ 43
  exact (Red.one O).solve ((Red.one O).sub hw) hn
    (mul_inv_cancel₀ (((Red.one O).sub hw).ne hn)) (by linear_combination -hp)

end J2.TwentyFour396
