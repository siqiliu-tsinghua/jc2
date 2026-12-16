module

public import J2.TripleDoubles.Trace
public import J2.GD.Double35.Terminal
public import J2.GD.TerminalValue

/-! # A fifth-power law from the first compressed coefficient of Q²/P³ -/

@[expose] public section
noncomputable section
namespace J2.TripleDoubles
open Polynomial Residue Poles Cluster MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V : Plane K} {f g L : K[X]} {J z a b x y v : K}

open GD

def Law (J u v : K) : Prop :=
  ∃ a : K, a^2-3*a+21 = 0 ∧ 3*J = 5*u^3*v^5*a

omit [IsAlgClosed K] in
theorem angle {A B T : K[X]} {u : K} (ht : EndForm 3 5 2 3 A B u (3*J)) (hj : J ≠ 0)
    (hd : T.degree < 18) (hr : T.coeff 17 = v*(A^3).coeff 18)
    (hdiv : A^3 ∣ X^0*B^2-T) : Law J u v := by
  obtain ⟨f,g,h⟩ := ht.compress (by simp [hj]) (by decide) (by decide) (by decide)
    (q := 5) rfl
  have hf : f.natDegree ≤ 2 := by have := h.small.low; omega
  have hg : g.natDegree ≤ 3 := by have := h.large.low; omega
  obtain ⟨a,ha,he⟩ := h.bracket
  have hn := quadratic_source ha h.rp h.small.base h.large.base (by omega) he hf (by decide)
  obtain ⟨h₃,h₄⟩ := Double35.coeff₃ h.jet hf hg
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 2 (by decide : 0 < 3) h.jet.base
  have hv := h.coefficient (p := 2) (j := 3) (d := 1) (w := 0)
    (by decide) (by decide) (by decide) rfl rfl hd hr hdiv hl
  have hh := h.high hf hg rfl rfl
  norm_num [h₃] at hh
  rw [eq_div_iff (by simp [h.unit])] at hh
  have h₁ := hl.first_coeff (by decide)
  norm_num at h₁
  have he' : v = u*f.coeff 1/3 := by
    apply mul_left_cancel₀ (pow_ne_zero 9 h.unit)
    linear_combination -hv + u^10*h₁/3
  let t := 9*f.coeff 2/f.coeff 1^2
  have ht' : t^2-3*t+3 = 0 := by
    unfold t
    field_simp
    linear_combination 3*h₄
  have hJ : J = u^8*f.coeff 1^5*(5*t*(2*t-1)/729) := by
    unfold t
    field_simp
    linear_combination -243*hh
  refine ⟨5*t-6,by linear_combination 25*ht',?_⟩
  rw [he',hJ]
  linear_combination 10/243*u^8*f.coeff 1^5*ht'

theorem local_law (h : Pair P Q f L J) (hz : f.rootMultiplicity z = 2)
    (hf : f = (X-C z)^2*g)
    (hv : Value (center z (P^3)) (center z (Q^2)) 18 100 4 v) : Law J (g.eval z) v := by
  have hh := h.chart hz (by decide)
  obtain ⟨U,V,path,hu,t⟩ := hh.forced (by decide +kernel) (by decide : Nat.Coprime 4 3) rfl
  have he := t.endForm hu path h.first h.second (h.centered z) hf (d := 1)
    rfl (by decide) rfl
  rw [map_pow,map_pow] at hv
  have hw := path.ratio hv (by decide)
  have hw' : Value (U^3) (y K^0*V^2) 18 100 4 v := by rwa [pow_zero,one_mul]
  obtain ⟨T,hd,hr,hdiv⟩ := hw'.weighted_power_leading (by decide) t.ap t.bp t.first
    (t.second.inward_power 2) (y_lead K 4 3 0) rfl (by decide) he.da
  rw [t.second.initial_power] at hdiv
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
  exact angle he h.jn hd hr hdiv

end J2.TripleDoubles
