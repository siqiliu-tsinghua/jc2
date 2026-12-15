module

public import J2.SixMark.Jet
public import J2.SixMark.Expansion
public import J2.SixMark.Scale

/-! # From the verified weighted table to the actual four leading coefficients -/

@[expose] public section
noncomputable section
namespace J2.SixMark
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R S : Type*} [CommRing R] [CommRing S] {f g w : R[X]}
variable {σ : ℕ → R} {z u v c k a b τ : R} {i j n : ℕ}

open Check Check.Filtered

theorem run_input (z u v c k a b τ : R) :
    Form.run ⟨z,atRoot u v c k a b τ⟩ input = polynomial z u v c k a b τ := by
  have hone (p : Point R) : Form.run p 1 = 1 := by
    change ((1:ℕ):R[X]) = 1
    rw [Nat.cast_one]
  simp [input,jet,polynomial,quart,Check.Filtered.factor,atRoot,map_ofNat,hone,
    value_prime _ (by decide : Nat.Prime 2),
    value_prime _ (by decide : Nat.Prime 3),
    value_prime _ (by decide : Nat.Prime 5),
    value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 11),
    value_prime _ (by decide : Nat.Prime 13),
    value_prime _ (by decide : Nat.Prime 17)]

theorem read [CharP R 5] {r : Check.Sum} (h : Sheet.Fits ⟨z,σ⟩ w angular)
    (hz : z^10 = 0) (hi : i ≤ 5) (he : leading n i r = true) :
    z^(9-n)*response w i = z^9*(2*(σ 17)^3*Check.eval σ r) := by
  have hh := Form.eq_zero (e:=⟨z,σ⟩) (by decide) (by decide) hz he
  rw [Form.run_sub,Form.run_mul,h.r hi,Form.run_mul,Form.run_input,
    Form.run_mul,Form.run_num,Form.run_param,Form.run_param,sub_eq_zero] at hh
  simp only [Check.Filtered.factor,value_one,mul_one,Nat.cast_ofNat] at hh
  rw [show 17^3=17*17*17 by decide,value_mul,value_mul,value_prime _ (by decide : Nat.Prime 17)] at hh
  apply C_injective
  simp only [map_mul,map_pow,map_ofNat] at hh ⊢
  linear_combination hh

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}

variable {γ : ℕ → O}
local notation "φ" => proj ρ 10

theorem read_scale (h : Sheet.Fits ⟨φ ρ,φ ∘ γ⟩ (s.w.map φ) angular)
    (hn : ρ ≠ 0) (hr : red ρ = 0) (hd : ρ^10 ∣ 5) (ht : red (γ 17) = 1)
    {r : Check.Sum} (hi : i ≤ 5) (hm : n ≤ 9) (he : leading n i r = true) :
    Initial ρ n (response s.w i) (2*Check.eval (red ∘ γ) r) := by
  let := char5 hr (by decide : 0 < 10) hd
  have hh := read h (nil ρ 10) hi he
  rw [response_map,Function.comp_apply,eval_map,← map_pow,← map_mul,
    ← map_pow φ,← map_pow φ,← map_ofNat φ (n:=2),← map_mul,← map_mul] at hh
  obtain ⟨y,hy,hy'⟩ := cut_factor hr (by decide : 9 < 10) (by rw [← map_pow];exact hh)
  refine ⟨y,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero (9-n) hn)
    rw [hy,← mul_assoc,← pow_add,Nat.sub_add_cancel hm]
  rw [hy',map_mul,map_mul,map_ofNat,map_pow,ht,one_pow,mul_one,eval_map]

structure Chart (s : Setup O) (ρ u v c k a b τ : O) : Prop where
  nz : ρ ≠ 0
  low : red ρ = 0
  depth : ρ^10 ∣ 5
  far : red τ = 1
  first : s.w.coeff 1 = ρ*u
  second : s.w.coeff 2 = ρ^2*v
  third : s.w.coeff 3 = ρ^4*c
  fourth : s.w.coeff 4 = ρ^4*k
  law : s.f.map (proj ρ 10) = (polynomial ρ u v c k a b τ).map (proj ρ 10)

theorem Chart.leading (h : Chart s ρ u v c k a b τ) :
    Leading s ρ (red ∘ atRoot u v c k a b τ) := by
  let := char5 h.low (by decide : 0 < 10) h.depth
  let γ := atRoot u v c k a b τ
  have hr : Sheet.Fits ⟨φ ρ,φ ∘ γ⟩ (s.w.map φ) angular := by
    apply Sheet.fits5 (nil ρ 10) _ (s.stem.map φ) verified
    rw [h.law,polynomial_map]
    unfold γ
    rw [atRoot_map,run_input]
  have ht : red (γ 17) = 1 := h.far
  refine ⟨h.nz,h.low,h.depth,⟨u,by rw [pow_one,h.first],?_⟩,⟨v,h.second,?_⟩,
    ⟨c,h.third⟩,⟨k,h.fourth,?_⟩,
    read_scale hr h.nz h.low h.depth ht (by decide) (by decide) firstRow,
    read_scale hr h.nz h.low h.depth ht (by decide) (by decide) nextRow,
    read_scale hr h.nz h.low h.depth ht (by decide) (by decide) minusRow,
    read_scale hr h.nz h.low h.depth ht (by decide) (by decide) lastRow⟩
  · rw [value_prime _ (by decide : Nat.Prime 2)];rfl
  · rw [value_prime _ (by decide : Nat.Prime 3)];rfl
  · rw [value_prime _ (by decide : Nat.Prime 5)];rfl

end J2.SixMark
