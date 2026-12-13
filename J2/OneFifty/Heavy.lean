module

public import J2.OneFifty.Input
public import J2.Residue.Mirror

/-! # The forced half-slope and the two conjugate triple centers -/

@[expose] public section
noncomputable section
namespace J2.OneFifty
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {a b d e l : ℕ} {z : K}

theorem slope (h : ChildStep 2 3 10 4 6 a b d e l)
    (ht : Sieve.survives 2 3 6 d e l = true) :
    a = 1 ∧ b = 2 ∧ d = 14 ∧ e = 7 ∧ l = 3 := by
  have check : Sieve.children 2 3 10 4 6
      (fun d e l => Sieve.survives 2 3 6 d e l && decide (¬(d = 14 ∧ e = 7 ∧ l = 3))) =
      false := by decide +kernel
  have he : d = 14 ∧ e = 7 ∧ l = 3 := by
    by_contra hn
    exact Bool.noConfusion (check.symm.trans (h.accept (by simp [ht,hn])))
  have := h.weight
  have := h.source
  omega

abbrev second (Q : Plane K) := reindex (inward 1 2) (-18) 1 Q

structure Heavy (P Q : Plane K) (z : K) : Prop where
  chart : Chart P Q 2 3 10 4 6
  tie : Tie P Q 2 3 6 1 2
  nz : z ≠ 0
  order : (border (child P)).rootMultiplicity z = 6
  square : ∃ g : Polynomial K, g.natDegree = 6 ∧ border (child P) = g^2
  pos : Chart (center z (child P)) (center z (second Q)) 2 3 14 7 3
  neg : Chart (center (-z) (child P)) (center (-z) (second Q)) 2 3 14 7 3

theorem Heavy.symm (h : Heavy P Q z) :
    mirror (child P) = child P ∧ mirror (second Q) = second Q :=
  ⟨mirror_half (m := 12) h.tie.first (by decide),mirror_half (m := 18) h.tie.second (by decide)⟩

variable [CharZero K] [IsAlgClosed K]

theorem resolve (h : Chart P Q 2 3 10 4 6) :
    ∃ U V z, Shifts 2 3 4 6 P Q U V ∧ Heavy U V z := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨he,H,hH,hm⟩⟩ := h.resolve
  · have ht := u.terminal he (h'.critical t u he) h'.bound (by decide)
    exact absurd ht (by decide)
  obtain ⟨z,l,v,hz,hc⟩ := h'.descend t u he hH hm
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := slope v (hc.survives v.smaller.le)
  have hn : z ≠ 0 := by
    rintro rfl
    rw [row_order_zero] at hz
    have hh := hH.column_class t.coprime
      (coeff_natTrailingDegree_ne_zero.mpr (hH.col_ne t.bp))
    rw [hz] at hh
    exact absurd hh (by decide)
  obtain ⟨α,β,hα,_,hu,_⟩ := hH.powers
  have hb : border (child U) = C α*(col H)^2 := by
    have hh := t.first.border_reindex 1
    unfold front at hu
    rw [hu] at hh
    change border (child U) = col (MvPolynomial.C α * H^2) at hh
    rw [hh,map_mul,map_pow,col_C]
  have hnn := mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero 2 (hH.col_ne t.bp))
  have ho (w : K) :
      (border (child U)).rootMultiplicity w = 2*(col H).rootMultiplicity w := by
    rw [hb,rootMultiplicity_mul hnn,rootMultiplicity_C,zero_add,order_pow (hH.col_ne t.bp)]
  have hs : (border (child U)).comp (-X) = border (child U) := by
    rw [← mirror_border,show mirror (child U) = child U from
      mirror_half (m := 12) t.first (by decide)]
  have hz' := congrArg (rootMultiplicity z) hs
  rw [order_comp (hb.trans_ne hnn) (by simp),eval_neg,eval_X,ho,ho,hz] at hz'
  refine ⟨U,V,z,path,h',t,hn,by rw [ho,hz],?_,hc,
    h'.child t u hH (-z) (by omega) (by decide)⟩
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq α (by decide : 0 < 2)
  have hpn : p ≠ 0 := fun he => hα (by rw [← hp,he]; simp)
  exact ⟨C p*col H,by rw [natDegree_C_mul hpn,hH.degree t.bp],by rw [hb,mul_pow,← map_pow C p,hp]⟩

theorem terminal_chart (h : Chart P Q 2 3 14 7 3) :
    ∃ U V, Shifts 2 3 7 3 P Q U V ∧ Chart U V 2 3 14 7 3 ∧ Tie U V 2 3 3 9 2 :=
  h.forced (by decide +kernel) (by decide) (by decide)

theorem contacts (h : Chart (center z P) (center z Q) 2 3 14 7 3) :
    ∃ U, Contact P z 6 9 2 U := by
  obtain ⟨U,V,path,h',t⟩ := terminal_chart h
  exact ⟨U,path.contact h'.first t.first⟩

end J2.OneFifty
