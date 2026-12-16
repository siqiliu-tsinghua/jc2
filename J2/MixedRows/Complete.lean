module

public import J2.MixedRows.Deviation

/-! # Specializing the full mixed system including the local eighth-row obstruction -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold FoldPlane Good IsLocalRing Sixteen

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {a : K}
variable {P Q : Plane K} {V : Board (ResidueField O)}

theorem Sheet.jacobian (h : Sheet T f b) (hp : tab P = T 8) (hq : tab Q = T 9) :
    cross 8 12 P Q = MvPolynomial.C (T 0 0 6)*(x K^6*y K^17) := by
  apply tab_ext
  intro k m
  rw [tab_cross,hp,hq,h.fg,tab,entry_monomial]
  exact if_congr ⟨fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩,fun ⟨a,b⟩ => ⟨b.symm,a.symm⟩⟩ rfl rfl

theorem realize {r : ℕ} (hp : tab P = T r) (hr : r ≠ 10) (g : RedBoard O T V) :
    ∃ U, RedPlane O P U ∧ tab U = V r := by
  have ht (k m : ℕ) : Red O (tab P k m) (V r k m) := by rw [hp]; exact g _ _ _ (fun h => (hr h).elim)
  obtain ⟨U,hU⟩ := RedPlane.of_entry (A := O) (P := P) (fun i j => (ht j i).mem)
  exact ⟨U,hU,funext fun k => funext fun m => (hU.coeff m k).unique (ht k m)⟩

structure Complete (T : Board K) : Prop extends Reduced T where
  extra : ∀ c, Shape T c → c = 0

theorem Sheet.complete [IsAlgClosed K] [CharP (ResidueField O) 103]
    (h : Sheet T (angle a) 1) (ha : Red O a 40) (g : RedBoard O T V) (hv : Reduced V) :
    Complete V := by
  refine ⟨hv,?_⟩
  intro c hc
  obtain ⟨P,Q,hp,hq⟩ := h.realize
  have he : border P = angle a^2 := by
    ext i; rw [FiveRows.tab_border,hp,h.first]
  have he' : border Q = angle a^3 := by
    ext i; rw [FiveRows.tab_border,hq,h.second]
  obtain ⟨P',hP,hp'⟩ := MixedRows.realize hp (by decide) g
  obtain ⟨Q',hQ,hq'⟩ := MixedRows.realize hq (by decide) g
  obtain ⟨W,hw,hu,hv'⟩ := hc.deviation hv hp' hq'
    ((Critical.reduce_border hP).eq ((angle_red ha).pow 2) he)
    ((Critical.reduce_border hQ).eq ((angle_red ha).pow 3) he')
  obtain ⟨hn,hd⟩ := angle_sep (K := ResidueField O)
  have h₂ : (2:ResidueField O) ≠ 0 := by simpa using nz (K := ResidueField O) (n := 2) (by decide)
  have ht := Critical.eighth hP hQ (ha.inv hn) he (root (ha.ne hn)) h₂ (inv_ne_zero hn) hu hv'
    (by rw [hw]; exact root hn) (by rwa [hw]) h.jn (h.jacobian hp hq)
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr h₂))

theorem specialize [CharZero K] [IsAlgClosed K] {L : K[X]} {R H : Plane K} {J : K}
    (h : Fifth P Q R H f L J b) (hl : Level (dir 1 1) P 40)
    (hs : Opposite.masses L = [2,1]) :
    ∃ (O : ValuationSubring K) (T : Board (ResidueField O)), CharP (ResidueField O) 103 ∧
      Complete T := by
  obtain ⟨O,T,a,hO,ha,hT⟩ := normalized h hl hs
  obtain ⟨U,V,hu,g,hv⟩ := hT.projective ha
  exact ⟨O,V,hO,hu.complete ha g hv⟩

end J2.MixedRows
