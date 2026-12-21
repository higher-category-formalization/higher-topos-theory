module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentRow
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedMirror

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits Opposite SSet HigherToposTheory
  LeanFormalizations.Quasicategories MorphismProperty
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories.TwistedAttachment

open Lower

set_option backward.isDefEq.respectTransparency false

instance twistedBoundary_mono (n : ℕ) : Mono (Tmap (boundary.{u} n).ι) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  rw [mono_iff_injective]
  intro x y h
  have h' := congrArg SSet.opObjEquiv h
  apply SSet.opObjEquiv.injective
  apply Subtype.ext
  exact h'

noncomputable def intoOffRow (n : ℕ) : T (boundary.{u} n).toSSet ⟶
    (offRowRegion n).toSSet :=
  Subcomplex.toRange (Tmap (boundary n).ι) ≫ regionInclusion Set.univ

@[reassoc] theorem intoOffRow_ι (n : ℕ) :
    intoOffRow.{u} n ≫ (offRowRegion n).ι = Tmap (boundary n).ι := by
  exact Subcomplex.toRange_ι _

/-- The original twisted-boundary map extends over the attached
region before the fixed first row along any left fibration. -/
theorem leftAnodyneExtensions_intoOffRow (n : ℕ) : leftAnodyneExtensions (intoOffRow.{u} n) := by
  change leftFibrations.llp _
  exact leftFibrations.llp.comp_mem _ _
    (leftFibrations.llp.of_isIso (Subcomplex.toRange (Tmap (boundary n).ι)))
    (leftAnodyneExtensions_offRowRegion n)

theorem extendOffRow {E B : SSet.{u}} (n : ℕ) {p : E ⟶ B} (hp : leftFibrations p)
    (a : T (boundary n).toSSet ⟶ E) (b : T (Δ[n] : SSet.{u}) ⟶ B)
    (h : a ≫ p = Tmap (boundary n).ι ≫ b) :
    ∃ v : (offRowRegion n).toSSet ⟶ E,
      intoOffRow n ≫ v = a ∧ v ≫ p = (offRowRegion n).ι ≫ b := by
  let sq : CommSq a (intoOffRow n) p ((offRowRegion n).ι ≫ b) :=
    ⟨by rwa [intoOffRow_ι_assoc]⟩
  have : HasLiftingProperty (intoOffRow n) p := leftAnodyneExtensions_intoOffRow n _ hp
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The actual twisted reflection is involutive in every degree. -/
@[simp, reassoc] theorem twistedMirror_twice (n : ℕ) :
    twistedMirror.{u} n ≫ twistedMirror n = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  change ((((stdSimplex.objEquiv (SSet.opObjEquiv x)).toOrderHom i.rev.rev).rev).rev) =
    (stdSimplex.objEquiv (SSet.opObjEquiv x)).toOrderHom i
  rw [Fin.rev_rev, Fin.rev_rev]

theorem twistedMirror_tgt (n : ℕ) :
    twistedMirror.{u} n ≫ tgt Δ[n] = src Δ[n] ≫ (stdSimplex.opIso ⦋n⦌).hom := by
  calc
    twistedMirror n ≫ tgt Δ[n] =
        twistedMirror n ≫ (tgt Δ[n] ≫ (stdSimplex.opIso ⦋n⦌).inv) ≫
          (stdSimplex.opIso ⦋n⦌).hom := by simp
    _ = twistedMirror n ≫ (twistedMirror n ≫ src Δ[n]) ≫
          (stdSimplex.opIso ⦋n⦌).hom := by rw [twistedMirror_src]
    _ = _ := by rw [← Category.assoc, ← Category.assoc (twistedMirror n), twistedMirror_twice,
      Category.id_comp]


noncomputable def twistedMirrorIso (n : ℕ) : T (Δ[n] : SSet.{u}) ≅ T (Δ[n] : SSet.{u}) where
  hom := twistedMirror n
  inv := twistedMirror n
  hom_inv_id := twistedMirror_twice n
  inv_hom_id := twistedMirror_twice n

@[simp, reassoc] theorem twistedMirrorBoundary_twice (n : ℕ) :
    twistedMirrorBoundary.{u} n ≫ twistedMirrorBoundary n = 𝟙 _ := by
  apply (cancel_mono (Tmap (boundary n).ι)).mp
  rw [Category.assoc, twistedMirrorBoundary_ι, ← Category.assoc,
    twistedMirrorBoundary_ι, Category.assoc, twistedMirror_twice, Category.comp_id, Category.id_comp]

end HigherToposTheory.AdjointFunctorCategories.TwistedAttachment
