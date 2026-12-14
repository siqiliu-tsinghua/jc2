module

public import J2.Eightfold.Five.Lift
public import J2.Eightfold.Five.Phase6
public import J2.Eightfold.Five.Phase10
public import J2.Eightfold.Five.Phase11
public import J2.Eightfold.Five.Phase26
public import J2.Eightfold.Five.Phase27
public import J2.Eightfold.Five.Phase31

/-! # No opposite endpoints for five light roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother.Five
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {M G : Polynomial K}

theorem exclude (v : Chart 5 7 M G) (h : Angle.Opposite (M.coeff 5) 1) : False := by
  obtain ⟨A,hA,p,z,u,w,hr,k,hk⟩ := project (read v) h
  apply hk
  rcases pair hr w.last with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Phase6.exclude (read_back (z := 6) (u := 31) w) k
  · exact Phase10.exclude (read_back (z := 10) (u := 26) w) k
  · exact Phase11.exclude (read_back (z := 11) (u := 27) w) k
  · exact Phase26.exclude (read_back (z := 26) (u := 10) w) k
  · exact Phase27.exclude (read_back (z := 27) (u := 11) w) k
  · exact Phase31.exclude (read_back (z := 31) (u := 6) w) k

end J2.Eightfold.Mother.Five
