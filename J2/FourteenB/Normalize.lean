module

public import J2.FourteenB.Single
public import J2.FourteenB.Quartic

/-! # Dilation of the unit center and the four-row test -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}

variable {D : ℕ}

theorem change (s : Setup O) (ha : red a = 1) :
    ∃ s' : Setup O, s'.f = stretch a s.f ∧ s'.f.map red = s.f.map red := by
  have hu : O.subtype a ≠ 0 := fun hz => by
    have he := O.subtype_injective (hz.trans (map_zero _).symm)
    exact zero_ne_one (by simpa only [he,map_zero] using ha : (0:E) = 1)
  have hr : (stretch a s.f).map red = s.f.map red := by
    ext i
    rw [coeff_map,stretch_coeff,map_mul,map_pow,ha,one_pow,mul_one,coeff_map]
  refine ⟨⟨stretch a s.f,stretch a s.g,stretch a s.w,s.J*O.subtype a^25,
    by rw [stretch_map,stretch_map]; exact s.angle.change hu,?_,by rw [hr];exact s.mark,
    by rw [stretch_map];exact s.trial.change hu⟩,rfl,hr⟩
  exact ⟨by rw [stretch_coeff,pow_zero,mul_one,s.stem.unit],
    (stretch_degree ..).trans s.stem.degree₁,(stretch_degree ..).trans s.stem.degree₂,
    by rw [← map_pow];exact agree_stretch s.stem.fourth a,
    by rw [← map_pow];exact agree_stretch s.stem.fifth a⟩

section
variable {R : Type*} [CommRing R] {α A : R}

def form (a t b d u v c : R) :=
  ((1+C a*X)^4+C u*X^2*(1+C a*X)^2+C v*X^3*(1+C a*X)+C c*X^4)*
    (1+C b*X+C d*X^2)*(1+C t*X^5)

theorem normalize (h : A*α = 1) (t b d u v c : R) :
    stretch α (form A t b d u v c) =
      model (t*α^5) (b*α) ((d-b^2)*α^2) (u*α^2) (v*α^3) (c*α^4) := by
  have hx : stretch α X = C α*X := X_comp
  have hc (t : R) : stretch α (C t) = C t := C_comp
  have hh : C A*(C α*X) = X := by rw [← mul_assoc,← map_mul,h,map_one,one_mul]
  simp only [form,map_mul,map_add,map_one,map_pow,hx,hc,hh,model,
    show (b*α)^2+(d-b^2)*α^2 = d*α^2 by ring]
  ring

end

/-- Only the center is unnormalized. The last five roots need only be
known up to the indicated precision. -/
structure Pattern (s : Setup O) (r : Gauge O 2200) (D : ℕ) (a τ b d u v c : O) : Prop where
  start : 841 ≤ D
  stop : D ≤ 1001
  center : red a = 1
  mark : red τ = 1 ∨ red τ = 3
  small : r.π^200 ∣ b
  constant : LogBlock.Level (r.π^400) d
  low₂ : r.π^338 ∣ u
  low₃ : r.π^507 ∣ v
  low₄ : r.π^676 ∣ c
  law : s.f.map (proj r.π D) = (form a τ b d u v c).map (proj r.π D)

theorem Pattern.read (h : Pattern s r D a τ b d u v c) :
    ∃ (s' : Setup O) (α : O), red α = 1 ∧ s'.f.map red = s.f.map red ∧
      Diagram s' r D (τ*α^5) (b*α) ((d-b^2)*α^2) (u*α^2) (v*α^3) (c*α^4) := by
  have hu := (residue_ne_zero_iff_isUnit _).mp (h.center.trans_ne one_ne_zero)
  obtain ⟨α,hα⟩ := hu.exists_right_inv
  have h₁ := congrArg red hα
  rw [map_mul,h.center,one_mul,map_one] at h₁
  obtain ⟨s',hs,he⟩ := change s h₁
  refine ⟨s',α,h₁,he,h.start,h.stop,by rw [map_mul,map_pow,h₁,one_pow,mul_one];exact h.mark,
    dvd_mul_of_dvd_left h.small _,?_,dvd_mul_of_dvd_left h.low₂ _,
    dvd_mul_of_dvd_left h.low₃ _,dvd_mul_of_dvd_left h.low₄ _,?_⟩
  · rw [show (b*α)^2+(d-b^2)*α^2 = d*α^2 by ring]
    exact h.constant.trans (LogBlock.Level.of_unit (by rw [map_pow,h₁,one_pow];exact one_ne_zero) rfl)
  let φ := proj r.π D
  have hm : (stretch α s.f).map φ = (stretch α (form a τ b d u v c)).map φ := by
    change (s.f.comp _).map _ = ((form ..).comp _).map _
    rw [map_comp,map_comp,h.law]
  rw [hs,hm,normalize hα]
  unfold φ
  simp only [model,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,Polynomial.map_pow,
    map_C,map_X,map_add,map_pow]

variable [CharP (ResidueField O) 5] [IsAlgClosed K]

theorem Pattern.one (h : Pattern s r D a τ b d u v c) (ht : red τ = 1)
    (hf : ExactFourth (s.f.map red)) :
    LogBlock.Level (r.π^440) u ∧ LogBlock.Level (r.π^840) v ∧ LogBlock.Level (r.π^840) c := by
  obtain ⟨s',α,hα,hs,hd⟩ := h.read
  obtain ⟨hu,hv,hc⟩ := hd.merged (by rw [map_mul,map_pow,hα,one_pow,mul_one,ht]) (hs.symm ▸ hf)
  have hn (i : ℕ) : red (α^i) ≠ 0 := by rw [map_pow,hα,one_pow];exact one_ne_zero
  exact ⟨hu.trans (LogBlock.Level.of_unit (hn 2) rfl).symm,
    hv.trans (LogBlock.Level.of_unit (hn 3) rfl).symm,
    hc.trans (LogBlock.Level.of_unit (hn 4) rfl).symm⟩

theorem Pattern.three (h : Pattern s r 1001 a τ b d u v c) (ht : red τ = 3)
    (hu : r.π^550 ∣ u) (hv : r.π^825 ∣ v) (hc : r.π^1100 ∣ c) :
    LogBlock.Level (r.π^600) u ∧ r.π^1001 ∣ v := by
  obtain ⟨s',α,hα,_,hd⟩ := h.read
  have hh : Single s' r (τ*α^5) (b*α) ((d-b^2)*α^2) (u*α^2) (v*α^3) (c*α^4) :=
    ⟨hd,by rw [map_mul,map_pow,hα,one_pow,mul_one,ht],
      dvd_mul_of_dvd_left hu _,dvd_mul_of_dvd_left hv _,dvd_mul_of_dvd_left hc _⟩
  have hn (i : ℕ) : red (α^i) ≠ 0 := by rw [map_pow,hα,one_pow];exact one_ne_zero
  exact ⟨hh.orders.1.trans (LogBlock.Level.of_unit (hn 2) rfl).symm,
    ((residue_ne_zero_iff_isUnit _).mp (hn 3)).dvd_mul_right.mp hh.orders.2⟩

end J2.FourteenB
