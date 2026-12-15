module

public import J2.SixMark.Low

/-! # The actual sextic gives a chart at the full width -/

@[expose] public section
noncomputable section
namespace J2.SixMark
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}
variable {W : Zoom 1 P s.G (5*s.u) U}

theorem forward (h : Frame s P V) (W : Zoom 1 P s.G (5*s.u) U) (hi : i ≤ 6) :
    (reflect 6 P).coeff i = W.ρ^i*W.F.coeff (6-i) := by
  rw [coeff_reflect,revAt_le hi,W.first.coeff W.nz,h.six,Nat.sub_sub_self hi]

theorem scaled (h : Frame s P V) (W : Zoom 1 P s.G (5*s.u) U) (hi : i ≤ 6) :
    ((reflect 6 P).map (proj W.ρ 10)).coeff i =
      proj W.ρ 10 W.ρ^i * proj W.ρ 10 (W.F.coeff (6-i)) := by
  rw [coeff_map,forward h W hi,map_mul,map_pow]

variable [CharP (ResidueField O) 5]

theorem full (h : Frame s P V) (hd : red W.d ≠ 0) :
    LogBlock.Level (W.ρ^20) 5 := by
  have hl := W.level s.unit hd
  rw [h.six,s.Gdegree] at hl
  exact hl.symm

theorem high (h : Frame s P V) (hd : red W.d ≠ 0) (hf : ExactFourth (s.f.map red)) :
    W.ρ^4 ∣ s.w.coeff 3 ∧ LogBlock.Level (W.ρ^4) (s.w.coeff 4) := by
  have hl := full h hd
  obtain ⟨_,d,_,he⟩ := s.stem.depth red s.mark
  obtain ⟨a,ha,h₄⟩ := s.stem.fourth_depth red
  constructor
  · apply power_dvd (by decide : 0 < 5)
    rw [← pow_mul,he]
    exact dvd_mul_of_dvd_left hl.dvd _
  apply LogBlock.Level.root _ (by decide : 0 < 5)
  rw [← pow_mul]
  exact hl.trans (LogBlock.Level.of_unit (ha hf) h₄)

variable [CharZero K]

theorem low (h : Frame s P V) (W : Zoom 1 P s.G (5*s.u) U)
    (hd : W.ρ^10 ∣ 5) : W.ρ ∣ s.w.coeff 1 ∧ W.ρ^2 ∣ s.w.coeff 2 := by
  let φ := proj W.ρ 10
  obtain ⟨h₁,h₂,_⟩ := coefficients (h.view φ (vanish.mpr hd))
  have hu : IsUnit (4:O) := by simpa using number_unit O (n:=4) (by decide)
  rw [scaled h W (by decide),coeff_map,← map_ofNat φ,← map_mul] at h₁
  have hx := cut_dvd (by decide : 1 ≤ 10) h₁.symm
  rw [pow_one] at hx
  have hv := hu.dvd_mul_left.mp hx
  rw [scaled h W (by decide),coeff_map,coeff_map,← map_ofNat φ (n:=4),← map_ofNat φ (n:=6),
    ← map_pow φ (s.w.coeff 1),← map_mul,← map_mul φ 6,← map_add] at h₂
  have hy := cut_dvd (by decide : 2 ≤ 10) h₂.symm
  exact ⟨hv,hu.dvd_mul_left.mp
    ((dvd_add_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv 2) 6)).mp hy)⟩

theorem chart (h : Frame s P V) (hd : red W.d ≠ 0) (hf : ExactFourth (s.f.map red)) :
    ∃ u v c k, red k ≠ 0 ∧ Chart s W.ρ u v c k (W.F.coeff 1) (W.F.coeff 0) (V.coeff 0) := by
  have h₅ := (pow_dvd_pow W.ρ (by decide : 10 ≤ 20)).trans (full h hd).dvd
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := low h W h₅
  obtain ⟨⟨c,hc⟩,h₄⟩ := high h hd hf
  obtain ⟨k,hk,hr⟩ := h₄.factor (pow_ne_zero _ W.nz)
  refine ⟨u,v,c,k,hr,W.nz,W.rz,h₅,h.far.factor.2.2.1,hu,hv,hc,hk,?_⟩
  let φ := proj W.ρ 10
  have hh := expand (h.view φ (vanish.mpr h₅)) (natDegree_map_le.trans
    (natDegree_reflect_le.trans (max_le le_rfl h.six.le)))
  rw [scaled h W (by decide),scaled h W (by decide),coeff_map,coeff_map,coeff_map,
    coeff_map,hu,hv,hc,hk] at hh
  rw [h.law,Polynomial.map_mul,h.far.forward φ (by rw [map_mul,vanish.mpr h₅,zero_mul]),
    hh,polynomial_map,polynomial]
  simp only [map_mul,map_pow,φ,show 6-5=1 by decide,show 6-6=0 by decide]

end J2.SixMark
