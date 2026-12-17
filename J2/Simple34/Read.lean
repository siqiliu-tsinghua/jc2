module

public import J2.Simple34.Law
public import J2.PowerTrace.Split
public import J2.Local.GridEnd

/-! # Reading the cubic angle on the inherited grid -/

@[expose] public section
noncomputable section
namespace J2.Simple34
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z v J : K}

variable {c k a b d N i : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem gap {t : ℤ} (h : Grid P 8 3 t)
    (hp : Bound (inward 3 1) P (-((3:ℤ)*k))) (hk : (initialCol P 3 1 k).natDegree = k)
    (hn : 0 < k) : ∀ j ≤ k, ¬3 ∣ k-j → (initialCol P 3 1 k).coeff j = 0 := by
  intro j hj h₀
  by_contra he
  have ht : (initialCol P 3 1 k).coeff k ≠ 0 := by
    have hne : initialCol P 3 1 k ≠ 0 := by intro h; rw [h,natDegree_zero] at hk; omega
    simpa only [← coeff_natDegree,hk] using leadingCoeff_ne_zero.mpr hne
  erw [initialCol,hp.border_reindex] at he ht
  obtain ⟨q,hq,h₁,h₂⟩ := h.gap (by decide : Nat.Coprime 3 1) (by decide)
    (k := k) he ht (by omega)
  omega

theorem read (h : Face 3 4 4 c k P Q f J) (hz : f.rootMultiplicity z = 1) (hc : 4 < c*1)
    (hs : Sieve.children 3 4 4 c 1 (Sieve.survives 3 4 1) = false)
    (hab : a.Coprime b) (ht : b*((3+4)*4-c) = a*6)
    (he : b*4 = a*1+d) (hd : 0 < d)
    (hi : b*i+a*(6-1) = a*8) (hn : a*6+(a*8+1) ≤ b*N)
    (hv : Value ((center z P)^2) ((center z Q)^2) 6 N i v) :
    ∃ A B T : K[X], EndForm 3 4 1 b A B (eval z (derivative f)) (b*J/d) ∧
      T.degree < 6 ∧ T.coeff 5 = v*(A^2).coeff 6 ∧ A^2 ∣ B^2-T ∧
      (a = 3 → b = 1 → ∀ t u : ℤ, Grid (center z P) 8 3 t → Grid (center z Q) 8 3 u →
        EndForm 3 4 1 3 A B (eval z (derivative f)) (b*J/d)) := by
  have hx := h.chart hz hc
  obtain ⟨U,V,path,h',t⟩ := hx.forced hs hab ht
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have hf := t.endForm h' path h.first h.second (h.centered z) hg he hd (by omega)
  have hu : eval z (derivative f) = g.eval z := by
    rw [hg,pow_one,derivative_mul,derivative_sub,derivative_X,derivative_C]
    simp
  rw [← hu] at hf
  obtain ⟨T,hT,hv',hdiv⟩ := (path.ratio hv (by decide)).leading (by decide) t.ap t.bp
    (t.first.inward_power 2) (t.second.inward_power 2) hi hn
    (by rw [t.first.initial_power,natDegree_pow,hf.da])
  rw [t.first.initial_power,t.second.initial_power] at hdiv
  rw [t.first.initial_power] at hv'
  refine ⟨_,_,T,hf,hT,hv',hdiv,?_⟩
  rintro rfl rfl l m hp hq
  obtain ⟨hp',hq'⟩ := path.grid_both hx hp hq
  exact ⟨hf.da,hf.db,hf.leadA,hf.leadB,gap hp' t.first hf.da (by decide),
    gap hq' t.second hf.db (by decide),hf.eqn⟩

end J2.Simple34
