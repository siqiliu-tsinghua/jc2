module

public import J2.FourteenB.Read
public import J2.Fourteen.Levels
public import J2.LogBlock.Digit

/-! # Setting up the first coefficient bounds for the two quadratic marks -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}
variable {D : ℕ} {B T : ResidueField O}

/-- A genuine angle with the indicated lower bounds, before the response equations. -/
structure Diagram (s : Setup O) (r : Gauge O 2200) (D : ℕ) (τ b l u v c : O) : Prop where
  start : 841 ≤ D
  stop : D ≤ 1001
  mark : red τ = 1 ∨ red τ = 3
  small : r.π^200 ∣ b
  constant : LogBlock.Level (r.π^400) (b^2+l)
  low₂ : r.π^338 ∣ u
  low₃ : r.π^507 ∣ v
  low₄ : r.π^676 ∣ c
  form : s.f.map (proj r.π D) = model (proj r.π D τ) (proj r.π D b) (proj r.π D l)
    (proj r.π D u) (proj r.π D v) (proj r.π D c)

variable [CharP (ResidueField O) 5]

namespace Diagram
variable (h : Diagram s r D τ b l u v c)
include h

local notation "ψ" => proj r.π n

omit [CharP (ResidueField O) 5] in
theorem lower (hn : n ≤ D) :
    s.f.map ψ = model (ψ τ) (ψ b) (ψ l) (ψ u) (ψ v) (ψ c) := by
  have he := congrArg (Polynomial.map (shorten r.π hn)) h.form
  rw [shorten_map] at he
  simp only [model,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
    map_X,map_C,shorten_apply,map_add,map_pow] at he ⊢
  exact he

theorem read {T : Sheet} {d : ℕ} (hn : 0 < n) (hn' : n ≤ D) (hd : n ≤ d)
    (hl : r.π^i ∣ l) (hu : r.π^j ∣ u) (hv : r.π^k ∣ v) (hc : r.π^m ∣ c)
    (he : Sheet.valid 5 d 19 8 (input i j k m) T = true) :
    Nonempty (View T i j k m n (s.w.map ψ) (ψ τ) (ψ b) (ψ l) (ψ u) (ψ v) (ψ c)) := by
  let := r.char hn (hn'.trans (h.stop.trans (by decide)))
  refine build (LogBlock.nil r.π n) hd (s.stem.map ψ) (h.lower hn') ?_ ?_ ?_ ?_ ?_ he
  all_goals rw [← map_pow]
  · exact map_dvd ψ h.small
  · exact map_dvd ψ hl
  · exact map_dvd ψ hu
  · exact map_dvd ψ hv
  · exact map_dvd ψ hc

theorem first_pass :
    proj r.π 441 (s.w.coeff 3) = proj r.π 441 (u+4*l) ∧
    proj r.π 441 (s.w.coeff 4) = proj r.π 441 (4*u) := by
  have hl : r.π^400 ∣ l := by
    have hh : r.π^400 ∣ b^2 := by
      rw [show 400 = 200*2 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd h.small _
    simpa only [add_sub_cancel_left] using dvd_sub h.constant.dvd hh
  let := r.char (by decide : 0 < 441) (by decide)
  obtain ⟨q⟩ := h.read (by decide : 0 < 441) ((by decide : 441 ≤ 841).trans h.start)
    le_rfl hl h.low₂ h.low₃ h.low₄ low_verified
  rw [← coeff_map,← coeff_map,map_add,map_mul,map_mul,map_ofNat (proj r.π 441)]
  exact ⟨q.initial3,q.initial4⟩

theorem refined : r.π^440 ∣ u ∧ r.π^440 ∣ l ∧ LogBlock.Level (r.π^200) b := by
  have h₄ : IsUnit (4:O) := by simpa using number_unit O (n:=4) (by decide)
  have h₂ : r.π^440 ∣ u := by
    apply h₄.dvd_mul_left.mp
    have hh := congrArg (shorten r.π (by decide : 440 ≤ 441)) h.first_pass.2
    rw [shorten_apply,shorten_apply,vanish.mpr (s.fourth_bound r (by decide))] at hh
    exact vanish.mp hh.symm
  have hl : r.π^440 ∣ l := by
    apply h₄.dvd_mul_left.mp
    have hh := congrArg (shorten r.π (by decide : 440 ≤ 441)) h.first_pass.1
    rw [shorten_apply,shorten_apply,vanish.mpr (s.third_level r (by decide)).dvd,
      map_add,vanish.mpr h₂,zero_add] at hh
    exact vanish.mp hh.symm
  refine ⟨h₂,hl,LogBlock.Level.root (n:=2) ?_ (by decide)⟩
  rw [← pow_mul]
  apply h.constant.congr (by decide : 400 < 440)
  rw [map_add,vanish.mpr hl,add_zero]

theorem shared (hn : 0 < n) (hn' : n ≤ 841) :
    Nonempty (View common 440 440 507 676 n (s.w.map ψ) (ψ τ) (ψ b) (ψ l) (ψ u) (ψ v) (ψ c)) :=
  h.read hn (hn'.trans h.start) hn' h.refined.2.1 h.refined.1 h.low₃ h.low₄ common_verified

theorem center_level (hf : ExactFourth (s.f.map red)) : LogBlock.Level (r.π^440) u := by
  have hu := (s.fourth_level r (by decide : 440*5 = 2200) hf).congr
    (by decide : 440 < 441) h.first_pass.2.symm
  have h₄ : IsUnit (4:O) := by simpa using number_unit O (n:=4) (by decide)
  exact hu.trans (by rw [mul_comm];exact (LogBlock.Level.of_unit
    ((residue_ne_zero_iff_isUnit _).mpr h₄) rfl).symm)

end Diagram

end J2.FourteenB
