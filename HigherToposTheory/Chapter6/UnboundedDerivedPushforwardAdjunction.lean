module

public import HigherToposTheory.Chapter6.HilbertCubeDerivedProperBaseChange
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint

import all HigherToposTheory.Chapter6.UnboundedDerivedProperBaseChangeFailure

/-!
# The global derived pushforward on unbounded complexes of abelian sheaves

Toward [HTT Remark 6.5.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=700)
(April 9, 2017, PDF p. 700, printed pp. 682–683) (partial).

Remark 6.5.4.3 says that in Spaltenstein's unbounded derived category of abelian sheaves the
basic functors are still defined, yet the proper base change theorem fails. The modules
`UnboundedDerivedProperBaseChangeFailure` and `HilbertCubeDerivedProperBaseChange` prove the
failure for every pair of right adjoints `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'` of the exact derived pullbacks,
taking the two adjunctions as inputs. This module constructs those adjunctions from K-injective
resolutions.

## Main results

* `derivedPullbackCounit` and `derivedPullbackRepresentableBy`: for a K-injective complex `J` on
  `X` and a continuous map `f : X ⟶ Y`, the object `Q(f_* J)` represents
  `A ↦ Hom_{D(X)}(f^* A, Q(J))`, naturally in `A : D(Shv_Ab(Y))`. No hypothesis beyond
  K-injectivity of `J` is used.
* `rightAdjointObjIsDefined_derivedPullback`: so the partial right adjoint of `f^*` is defined at
  every K-injective complex.
* `isLeftAdjoint_derivedPullback`: if every complex of abelian sheaves on `X` has a K-injective
  resolution, then `f^* : D(Shv_Ab(Y)) ⥤ D(Shv_Ab(X))` is a left adjoint.
* `derivedPushforward`, `derivedPullbackPushforwardAdjunction`: the resulting global derived
  pushforward `Rf_*` and the adjunction `f^* ⊣ Rf_*`.
* `derivedPushforwardObjIso`, `derivedPushforwardObjIsoOfQuasiIso`: `Rf_*` is computed by
  applying `f_*` to a K-injective resolution.
* `not_isIso_derivedBaseChangeMate_derivedPushforward` and
  `not_isIso_hilbertCube_derivedBaseChangeMate_derivedPushforward`: the base change
  transformation `ψ^* Rπ_* ⟶ Rπ'_* ψ'^*` built from these derived pushforwards is not an
  isomorphism, on the coherent square `S^ℕ × [0, 1] ⟶ [0, 1]` and on the compact Hausdorff
  Hilbert cube square `Q × [0, 1] ⟶ [0, 1]`.

## Scope note

The resolution hypothesis is written out as
`∀ K, ∃ (I) (_ : I.IsKInjective) (i : K ⟶ I), QuasiIso i`. This is the unfolding of
`LeanFormalizations.HomologicalAlgebra.HasKInjectiveResolutions`, which lean-formalizations
proves for every Grothendieck abelian category
(`hasKInjectiveResolutions_of_grothendieckAbelian`, lean-formalizations #1320). That theorem is
newer than the Book's lean-formalizations pin, so the hypothesis stays explicit here and
`docs/ledger.csv` row `6.5.4.3` stays `blocked`. Categories of abelian sheaves on a topological
space are Grothendieck abelian in Mathlib, so the hypothesis can be discharged for every space
once the pin includes that theorem.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w₁ w₂

namespace HigherToposTheory
namespace UnboundedDerivedProperBaseChange

noncomputable section

section Representability

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w₁} (Y.Sheaf AddCommGrpCat.{u})]
  [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})]

/-- The degreewise counit `f^* f_* J ⟶ J` of `f^* ⊣ f_*` on a complex of abelian sheaves. -/
def pullbackPushforwardCounitMap (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J) ⟶
      J where
  f n := (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).counit.app (J.X n)
  comm' i j _ :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).counit.naturality
      (J.d i j)).symm

/-- The counit `f^* Q(f_* J) ⟶ Q(J)` in the derived category, for any complex `J`. -/
def derivedPullbackCounit (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) :
    (derivedPullback f).obj
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J)) ⟶
      DerivedCategory.Q.obj J :=
  (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).mapDerivedCategoryFactors.hom.app _ ≫
    DerivedCategory.Q.map (pullbackPushforwardCounitMap f J)

/-- The inverse of `derivedHomEquiv_of_isKInjective` is `φ ↦ f^* φ ≫ counit`. -/
theorem derivedHomEquiv_of_isKInjective_symm_apply
    (B : CochainComplex (Y.Sheaf AddCommGrpCat.{u}) ℤ)
    (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective]
    (φ : DerivedCategory.Q.obj B ⟶ DerivedCategory.Q.obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J)) :
    (derivedHomEquiv_of_isKInjective f B J).symm φ =
      (derivedPullback f).map φ ≫ derivedPullbackCounit f J := by
  let fL := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
  let fR := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
  let counitMap := pullbackPushforwardCounitMap f J
  let eQhR := Equiv.ofBijective DerivedCategory.Qh.map
    (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ _).obj B)
      (((fR.mapHomologicalComplex (.up ℤ)).obj J) :
        CochainComplex (Y.Sheaf AddCommGrpCat.{u}) ℤ))
  let φh : (HomotopyCategory.quotient _ _).obj B ⟶
      (HomotopyCategory.quotient _ _).obj ((fR.mapHomologicalComplex (.up ℤ)).obj J) :=
    eQhR.symm ((DerivedCategory.quotientCompQhIso _).hom.app B ≫ φ ≫
      (DerivedCategory.quotientCompQhIso _).inv.app _)
  obtain ⟨k, hk⟩ := (HomotopyCategory.quotient _ _).map_surjective φh
  have hφ : φ = DerivedCategory.Q.map k := by
    have h1 : DerivedCategory.Qh.map φh =
        (DerivedCategory.quotientCompQhIso _).hom.app B ≫ φ ≫
          (DerivedCategory.quotientCompQhIso _).inv.app _ :=
      eQhR.apply_symm_apply _
    rw [← hk] at h1
    calc φ = (DerivedCategory.quotientCompQhIso _).inv.app B ≫
          ((DerivedCategory.quotientCompQhIso _).hom.app B ≫ φ ≫
            (DerivedCategory.quotientCompQhIso _).inv.app _) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app _ := by simp
      _ = (DerivedCategory.quotientCompQhIso _).inv.app B ≫
          DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map k) ≫
          (DerivedCategory.quotientCompQhIso _).hom.app _ := by rw [h1]
      _ = DerivedCategory.Q.map k := by
        rw [DerivedCategory.quotientCompQhIso_hom_naturality]
        simp
  subst hφ
  have hRHS : (derivedPullback f).map (DerivedCategory.Q.map k) ≫ derivedPullbackCounit f J =
      fL.mapDerivedCategoryFactors.hom.app B ≫
        DerivedCategory.Q.map ((fL.mapHomologicalComplex (.up ℤ)).map k ≫ counitMap) := by
    dsimp only [derivedPullbackCounit]
    rw [fL.mapDerivedCategoryFactors_hom_naturality_assoc, ← Functor.map_comp]
  rw [hRHS]
  have hmap : eQhR.symm ((DerivedCategory.quotientCompQhIso _).hom.app B ≫
        DerivedCategory.Q.map k ≫ (DerivedCategory.quotientCompQhIso _).inv.app _) =
      (HomotopyCategory.quotient _ _).map k := by
    apply eQhR.injective
    rw [eQhR.apply_symm_apply]
    change _ = DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map k)
    rw [DerivedCategory.quotientCompQhIso_inv_naturality]
    simp
  have hinv : (homotopyHomEquiv f B J).symm ((HomotopyCategory.quotient _ _).map k) =
      (HomotopyCategory.quotient _ _).map
        ((fL.mapHomologicalComplex (.up ℤ)).map k ≫ counitMap) := by
    change (fL.mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient _ _).map k) ≫
        (HomotopyCategory.quotient _ _).map counitMap = _
    change (HomotopyCategory.quotient _ _).map ((fL.mapHomologicalComplex (.up ℤ)).map k) ≫
        (HomotopyCategory.quotient _ _).map counitMap = _
    rw [← Functor.map_comp]
  dsimp [derivedHomEquiv_of_isKInjective]
  change (fL.mapDerivedCategoryFactors.hom.app B ≫
      (DerivedCategory.quotientCompQhIso _).inv.app _) ≫
    DerivedCategory.Qh.map ((homotopyHomEquiv f B J).symm
      (eQhR.symm ((DerivedCategory.quotientCompQhIso _).hom.app B ≫
        DerivedCategory.Q.map k ≫ (DerivedCategory.quotientCompQhIso _).inv.app _))) ≫
    (DerivedCategory.quotientCompQhIso _).hom.app J = _
  rw [hmap, hinv, DerivedCategory.quotientCompQhIso_hom_naturality]
  simp

/-- For a K-injective complex `J`, composing `f^* φ` with the counit is a bijection
`Hom_{D(Y)}(A, Q(f_* J)) → Hom_{D(X)}(f^* A, Q(J))` for every object `A` of `D(Shv_Ab(Y))`. -/
theorem bijective_derivedPullback_map_comp_counit
    (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective]
    (A : DerivedCategory (Y.Sheaf AddCommGrpCat.{u})) :
    Function.Bijective (fun φ : A ⟶ DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J) ↦
      (derivedPullback f).map φ ≫ derivedPullbackCounit f J) := by
  let B := DerivedCategory.Q.objPreimage A
  let e : DerivedCategory.Q.obj B ≅ A := DerivedCategory.Q.objObjPreimageIso A
  let pre : (A ⟶ DerivedCategory.Q.obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J)) ≃
      (DerivedCategory.Q.obj B ⟶ DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J)) :=
    Iso.homCongr e.symm (Iso.refl _)
  let post : ((derivedPullback f).obj (DerivedCategory.Q.obj B) ⟶ DerivedCategory.Q.obj J) ≃
      ((derivedPullback f).obj A ⟶ DerivedCategory.Q.obj J) :=
    Iso.homCongr ((derivedPullback f).mapIso e) (Iso.refl _)
  have hcomp : (fun φ : A ⟶ DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J) ↦
      (derivedPullback f).map φ ≫ derivedPullbackCounit f J) =
      post ∘ (derivedHomEquiv_of_isKInjective f B J).symm ∘ pre := by
    funext φ
    simp only [Function.comp_apply, derivedHomEquiv_of_isKInjective_symm_apply]
    dsimp [pre, post]
    simp
  rw [hcomp]
  exact post.bijective.comp ((derivedHomEquiv_of_isKInjective f B J).symm.bijective.comp
    pre.bijective)

/-- For a K-injective complex `J` on `X`, the object `Q(f_* J)` represents the functor
`A ↦ Hom_{D(X)}(f^* A, Q(J))` on `D(Shv_Ab(Y))`. -/
def derivedPullbackRepresentableBy
    (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective] :
    ((derivedPullback f).op ⋙ yoneda.obj (DerivedCategory.Q.obj J)).RepresentableBy
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J)) where
  homEquiv {A} := Equiv.ofBijective _ (bijective_derivedPullback_map_comp_counit f J A)
  homEquiv_comp g φ := by simp

/-- The partial right adjoint of the derived pullback `f^*` is defined at every K-injective
complex. -/
theorem rightAdjointObjIsDefined_derivedPullback
    (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective] :
    (derivedPullback f).rightAdjointObjIsDefined (DerivedCategory.Q.obj J) :=
  (derivedPullbackRepresentableBy f J).isRepresentable

/-- If every complex of abelian sheaves on `X` has a K-injective resolution, then the derived
pullback `f^* : D(Shv_Ab(Y)) ⥤ D(Shv_Ab(X))` on unbounded derived categories is a left adjoint. -/
theorem isLeftAdjoint_derivedPullback
    (h : ∀ K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ,
      ∃ (I : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) (_ : I.IsKInjective) (i : K ⟶ I),
        QuasiIso i) :
    (derivedPullback f).IsLeftAdjoint := by
  apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
  ext A
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  obtain ⟨I, hI, i, hi⟩ := h (DerivedCategory.Q.objPreimage A)
  have e : DerivedCategory.Q.obj I ≅ A :=
    (asIso (DerivedCategory.Q.map i)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso A
  exact ((derivedPullbackRepresentableBy f I).ofIso
    (Functor.isoWhiskerLeft (derivedPullback f).op (yoneda.mapIso e))).isRepresentable

end Representability

section GlobalAdjunction

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w₁} (Y.Sheaf AddCommGrpCat.{u})]
  [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})]
  (h : ∀ K : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ,
    ∃ (I : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) (_ : I.IsKInjective) (i : K ⟶ I),
      QuasiIso i)

/-- The global derived pushforward `Rf_* : D(Shv_Ab(X)) ⥤ D(Shv_Ab(Y))` on unbounded derived
categories, defined when every complex on `X` has a K-injective resolution. -/
def derivedPushforward :
    DerivedCategory (X.Sheaf AddCommGrpCat.{u}) ⥤ DerivedCategory (Y.Sheaf AddCommGrpCat.{u}) :=
  haveI := isLeftAdjoint_derivedPullback f h
  (derivedPullback f).rightAdjoint

/-- The adjunction `f^* ⊣ Rf_*` on unbounded derived categories of abelian sheaves. -/
def derivedPullbackPushforwardAdjunction : derivedPullback f ⊣ derivedPushforward f h :=
  haveI := isLeftAdjoint_derivedPullback f h
  Adjunction.ofIsLeftAdjoint (derivedPullback f)

/-- On a K-injective complex `J`, the derived pushforward is the degreewise pushforward:
`Rf_* Q(J) ≅ Q(f_* J)`. -/
def derivedPushforwardObjIso
    (J : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective] :
    (derivedPushforward f h).obj (DerivedCategory.Q.obj J) ≅
      DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj J) :=
  rightAdjointObjIsoOfIsKInjective f (derivedPullbackPushforwardAdjunction f h) J

/-- The derived pushforward of any complex `K` is computed by a K-injective resolution
`i : K ⟶ I`: `Rf_* Q(K) ≅ Q(f_* I)`. -/
def derivedPushforwardObjIsoOfQuasiIso
    {K I : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℤ} [I.IsKInjective] (i : K ⟶ I)
    [QuasiIso i] :
    (derivedPushforward f h).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj I) :=
  (derivedPushforward f h).mapIso (asIso (DerivedCategory.Q.map i)) ≪≫
    derivedPushforwardObjIso f h I

end GlobalAdjunction

section ProperBaseChangeFailure

open HilbertCubeDerivedProperBaseChange

/-- **Failure of proper base change for the derived pushforward, coherent square.** Assume that
complexes of abelian sheaves on `S^ℕ × [0, 1]` and on `S^ℕ` have K-injective resolutions. Then on
the proper base change square `S^ℕ × {0} ↪ S^ℕ × [0, 1] ⟶ [0, 1] ↩ {0}` the base change
transformation `ψ^* Rπ_* ⟶ Rπ'_* ψ'^*` of the global derived pushforwards is not an
isomorphism. -/
theorem not_isIso_derivedBaseChangeMate_derivedPushforward
    [HasDerivedCategory.{w₁} (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})]
    (hTotal : ∀ K : CochainComplex (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ,
      ∃ (I : CochainComplex (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ) (_ : I.IsKInjective)
        (i : K ⟶ I), QuasiIso i)
    (hSeq : ∀ K : CochainComplex (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ,
      ∃ (I : CochainComplex (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ℤ) (_ : I.IsKInjective)
        (i : K ⟶ I), QuasiIso i) :
    ¬ IsIso (derivedBaseChangeMate square_comm
      (derivedPullbackPushforwardAdjunction projMap.{u} hTotal)
      (derivedPullbackPushforwardAdjunction fiberProj.{u} hSeq)) :=
  not_isIso_derivedBaseChangeMate _ _

/-- **Failure of proper base change for the derived pushforward, Hilbert cube square.** Assume
that complexes of abelian sheaves on `Q × [0, 1]` and on the Hilbert cube `Q` have K-injective
resolutions. Then on the compact Hausdorff proper base change square
`Q × {0} ↪ Q × [0, 1] ⟶ [0, 1] ↩ {0}` the base change transformation
`ψ^* Rπ_* ⟶ Rπ'_* ψ'^*` of the global derived pushforwards is not an isomorphism. -/
theorem not_isIso_hilbertCube_derivedBaseChangeMate_derivedPushforward
    [HasDerivedCategory.{w₁} (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w} (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{v} (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})]
    (hTotal : ∀ K : CochainComplex (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ℤ,
      ∃ (I : CochainComplex (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ℤ)
        (_ : I.IsKInjective) (i : K ⟶ I), QuasiIso i)
    (hCube : ∀ K : CochainComplex (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ℤ,
      ∃ (I : CochainComplex (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ℤ)
        (_ : I.IsKInjective) (i : K ⟶ I), QuasiIso i) :
    ¬ IsIso (derivedBaseChangeMate hilbertCubeSquare_comm
      (derivedPullbackPushforwardAdjunction hilbertCubeProj.{0} hTotal)
      (derivedPullbackPushforwardAdjunction hilbertCubeFiberProj.{0} hCube)) :=
  not_isIso_hilbertCube_derivedBaseChangeMate _ _

end ProperBaseChangeFailure

end

end UnboundedDerivedProperBaseChange
end HigherToposTheory
