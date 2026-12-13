module

public import J2.Approx.DoubleClock
public import J2.Approx.DoubleTerm
public import J2.GD.Light

/-!
# A family of full 2:3 columns with simple and double roots

The first possible failure of a polynomial square approximation is at
q = (5D-c)/3. Before that order each error can be divided by the
border root. At equality the positive clock rules out the error.
-/

@[expose] public section
noncomputable section
namespace J2.Poles.Data
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f g : Polynomial K} {J z t : K} {D c a q : ℕ}

theorem simple_error (h : Data 2 3 D c D 1 P Q R f J) (hc : c < D)
    (ha : a+1 ≤ 2*D) (ht : GD.lightTestBefore (2*D) c 2 (a+1) = false)
    (hz : f.rootMultiplicity z = 1) (hr : PowerRow 2 P q g) (hq : q ≤ a) :
    1 ≤ g.rootMultiplicity z := by
  have hp : Starts (center z P) (2*1) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,hz])
  obtain ⟨U,path,hs,hb⟩ := GD.unit_until (E := 2*D) (F := 3*D) (c := c) hp
    (by decide) (by omega) (W := MvPolynomial.C J)
    (by rw [← add_mul,mul_comm (x K^_),h.centered z]) (by simp [h.jn]) ha ht
  have hh := hr.order (n := 2) (m := 1) (by decide) (by decide) path hs hb (by decide)
  by_contra! hn
  rw [show g.rootMultiplicity z = 0 by omega,mul_zero] at hh
  omega

theorem doubles (h : Data 2 3 D c D 1 P Q R f J) (hc : c < D) (hh : D < c*2)
    (he : 5*D = 3*a+c) (hco : a.Coprime 3)
    (hs : Sieve.children 2 3 D c 2 (Sieve.survives 2 3 2) = false)
    (ht : GD.lightTestBefore (2*D) c 2 (a+1) = false)
    (hz : f.rootMultiplicity z = 1) (hd : f.rootMultiplicity t = 2)
    (hm : ∀ w : K, f.rootMultiplicity w ≤ 2) : False := by
  let d := 3*D-a*2
  have hdp : 0 < d := by dsimp [d]; omega
  have hde : 3*D = a*2+d := by dsimp [d]; omega
  have heq : 3*((2+3)*D-c) = a*((2+3)*2-1) := by omega
  have heq' : 3*((2+3)*D-c)+a = a*(2*2+3*2) := by omega
  let κ := -8*((3:K)*J/d)/9
  have hn : κ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num)
    (div_ne_zero (mul_ne_zero (by norm_num) h.jn) (Nat.cast_ne_zero.mpr hdp.ne'))) (by norm_num)
  have force (w : K) (hw : f.rootMultiplicity w = 2) :=
    (h.chart hw hh).forced hs hco heq
  have lift : ∃ S, border S = f ∧ Level (dir 1 1) S D ∧ x K^(a+1) ∣ P-S^2 := by
    refine Approx.lift (by decide) h.monic.ne_zero h.degree h.first h.table.first ?_
    intro q g hq hr hl
    have h₁ (w : K) (hw : f.rootMultiplicity w = 1) :=
      h.simple_error hc (by omega) ht hw hr (by omega)
    have h₂ (w : K) (hw : f.rootMultiplicity w = 2) :
        1 ≤ g.rootMultiplicity w ∧ (q < a → 2 ≤ g.rootMultiplicity w) := by
      obtain ⟨U,V,path,hp,ht'⟩ := force w hw
      have hh' := hr.order (by decide) (by decide) path hp.first ht'.first (by decide)
      by_cases h₀ : g.rootMultiplicity w = 0
      · rw [h₀,mul_zero] at hh'
        omega
      refine ⟨by omega,fun _ => ?_⟩
      by_contra! ha
      rw [show g.rootMultiplicity w = 1 by omega,mul_one] at hh'
      omega
    rcases (show q ≤ a by omega).eq_or_lt with rfl|hlt
    · obtain ⟨S,hS⟩ := h.clock
      exfalso
      have hb : (c:K)*2-D ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hh.ne')
      refine Approx.double_clock hS h.degree hc hz hm hr.nz (by omega) ?_ hn hb ?_
      · intro w hw
        apply (rootMultiplicity_pos hr.nz).mp
        have hh' := (rootMultiplicity_pos h.monic.ne_zero).mpr hw
        have := hm w
        by_cases hu : f.rootMultiplicity w = 1
        · exact h₁ w hu
        exact (h₂ w (by omega)).1
      · intro w p hw hf hp
        obtain ⟨U,V,path,hc',tt⟩ := force w hw
        have form := tt.endForm hc' path h.first h.second (h.centered w) hf hde hdp heq'
        rw [← hr.double_linear path hc'.first tt.first hco]
        simpa only [κ,Nat.cast_ofNat] using form.cube hp
    rw [show 2-1 = (1:ℕ) from rfl,pow_one]
    apply GD.dvd_of_orders h.monic.ne_zero
    intro w
    have := hm w
    by_cases hw : f.rootMultiplicity w = 2
    · exact hw.trans_le ((h₂ w hw).2 hlt)
    by_cases hu : f.rootMultiplicity w = 1
    · exact hu.trans_le (h₁ w hu)
    omega
  obtain ⟨S,_,_,hS⟩ := lift
  obtain ⟨U,V,path,hc',tt⟩ := force t hd
  obtain ⟨p,hp,hp'⟩ := order_factor h.monic.ne_zero t
  rw [hd] at hp
  have form := tt.endForm hc' path h.first h.second (h.centered t) hp hde hdp heq'
  have hx := path.vanish hS hc'.first tt.first hco tt.ap (by decide) (by decide)
    (by decide) (by omega) (i := 1) (by omega) (by decide)
  have hy := form.cube hp'
  rw [hx,zero_pow (by decide : 3 ≠ 0)] at hy
  exact mul_ne_zero hn hp' (by simpa only [κ,Nat.cast_ofNat] using hy.symm)

end J2.Poles.Data
