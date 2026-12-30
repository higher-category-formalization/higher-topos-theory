module

public import HigherToposTheory.Chapter5.EquationalTheoryIndCategories
public import HigherToposTheory.Chapter5.FiniteLoopIndObstruction
public import HigherToposTheory.Chapter5.IndFinitePosetDiagrams
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import all HigherToposTheory.Chapter5.AbelianGroupIndCompletion
import all HigherToposTheory.Chapter5.FiniteLoopIndObstruction
import all HigherToposTheory.Chapter5.IndFinitePosetDiagrams
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences

/-!
# The comparison of Proposition 5.3.5.15 for the finite loop

[HTT Warning 5.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428),
April 2017, printed p. 410. Proposition 5.3.5.15 fails when the finite poset is replaced by the
finite simplicial set `K` obtained from `Δ¹` by identifying its endpoints. Here this is stated for
the `∞`-categorical comparison of Proposition 5.3.5.15, in the form of `indDiagramEmbedding` and
`categoricalEquivalences_of_areHomotopic_indDiagramEmbedding`.

Let `C` be the nerve of a small model of the category of finitely generated abelian groups, and
`κ = ω`. The Yoneda embedding gives a functor `Fun(K, C) ⟶ Fun(K, Ind_ω(C))`
(`indShapeEmbedding`). It extends to an `ω`-continuous functor
`F : Ind_ω(Fun(K, C)) ⟶ Fun(K, Ind_ω(C))`
(`exists_isSmallKappaContinuous_extension_indShapeEmbedding`), but no such extension is
essentially surjective (`not_essSurj_loopIndComparison`), so none is an equivalence.

The proof transfers the ordinary obstruction of `FiniteLoopIndObstruction`.
* `IsOrdinaryIndCompletion.exists_isCategoricalEquivalence_indObjects_nerve` identifies `Ind_ω(C)`
  with the nerve of the category of abelian groups, compatibly with the
  Yoneda embedding on objects. So `Fun(K, Ind_ω(C))` is equivalent to the simplicial function space
  `Fun(K, N(Ab))`.
* A preimage under `F` of rational division `q ↦ q / 2` is a small filtered colimit of objects of
  `Fun(K, C)`, and `F` preserves it. Its image in `Fun(K, N(Ab))` is a filtered colimit of loop
  diagrams of finitely generated groups whose apex is isomorphic to rational division. This
  contradicts `no_filteredColimit_of_iso`.

The shape `K` lives in the universe of `C`, and `Fun(K, Ind_ω(C))` uses its universe lift, as in
`indDiagramEmbedding`. `loopULiftIso` identifies the lift with the loop one universe up.

Misprint: the printed example is the map `q ↦ nq`, which is a filtered colimit of endomorphisms of
finitely generated abelian groups. The intended map is `q ↦ q / n`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### The comparison for an arbitrary shape -/

section Shape

variable (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) (K : SSet.{u})

/-- The functor `Fun(K, C) ⟶ Fun(K, Ind_κ(C))` given by the Yoneda embedding of `C`. For the nerve
of a finite poset it is `indDiagramEmbedding`. -/
@[expose] def indShapeEmbedding : (SSet.uliftFunctor.{u + 1, u}).obj ((ihom K).obj C) ⟶
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj K)).obj (indObjects C κ : SSet.{u + 1}) :=
  simplicialULiftExpComparison.{u, u + 1} K C ≫ (ihom _).map (indYonedaEmbedding C κ hκ)

/-- For the nerve of a poset, `indShapeEmbedding` is the functor of HTT Proposition 5.3.5.15. -/
theorem indShapeEmbedding_nerve (A : Type u) [PartialOrder A] :
    indShapeEmbedding C hκ (nerve A) = indDiagramEmbedding C hκ A :=
  rfl

/-- For every shape `K`, the functor `Fun(K, C) ⟶ Fun(K, Ind_κ(C))` extends to a `κ`-continuous
functor `Ind_κ(Fun(K, C)) ⟶ Fun(K, Ind_κ(C))`, as in HTT Proposition 5.3.5.15. -/
theorem exists_isSmallKappaContinuous_extension_indShapeEmbedding :
    ∃ F : (indObjects ((ihom K).obj C) κ : SSet.{u + 1}) ⟶
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj K)).obj (indObjects C κ : SSet.{u + 1}),
      IsSmallKappaContinuous.{u + 1, v, u} F κ ∧
        AreHomotopic (indYonedaEmbedding _ κ hκ ≫ F) (indShapeEmbedding C hκ K) := by
  have hD := (hasSmallKappaFilteredColimits_indObjects C hκ).diagramCategory
    ((SSet.uliftFunctor.{u + 1, u}).obj K)
  obtain ⟨F, hF, h⟩ := (isFreeCocompletion_indYonedaEmbedding ((ihom K).obj C)
    hκ).exists_extension ((admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hD)
      (g := indShapeEmbedding C hκ K) fun _ _ h ↦ h.elim
  exact ⟨F, (preservesColimitsIndexedBy_smallFilteredShapes_iff
    (hasSmallKappaFilteredColimits_indObjects _ hκ) F).1 hF, h⟩

end Shape

namespace FiniteLoopIndObstruction

/-! ### Isomorphic vertices of the function space -/

/-- Isomorphic vertices of `Fun(K, N(Ab))` decode to isomorphic loop diagrams. -/
theorem nonempty_decode_iso {v w : functionSpaceAb _⦋0⦌}
    (i : HomotopyCategory.mk v ≅ HomotopyCategory.mk w) : Nonempty (decode v ≅ decode w) := by
  let e := functorNerveIso loop (Cat.of Ab)
  let E := homotopyCategoryNerveEquivalence ((loop : SSet.{1}).HomotopyCategory ⥤ (Cat.of Ab))
  let i' := (mapHomotopyCategory e.hom).mapIso i
  have hv := homotopyCategoryNerveEquivalence_functor_obj (e.hom.app (op ⦋0⦌) v)
  have hw := homotopyCategoryNerveEquivalence_functor_obj (e.hom.app (op ⦋0⦌) w)
  exact ⟨eqToIso hv.symm ≪≫ E.functor.mapIso i' ≪≫ eqToIso hw⟩

/-- Finite generation of the group at the loop vertex only depends on the isomorphism class. -/
theorem module_finite_underlyingGroup_of_iso {v w : functionSpaceAb _⦋0⦌}
    (i : HomotopyCategory.mk v ≅ HomotopyCategory.mk w) (hv : Module.Finite ℤ (underlyingGroup v)) :
    Module.Finite ℤ (underlyingGroup w) := by
  obtain ⟨α⟩ := nonempty_decode_iso i
  have : Module.Finite ℤ (moduleDown.obj ((decode v).obj rootObject)) := hv
  exact Module.Finite.equiv (moduleDown.mapIso (α.app rootObject)).toLinearEquiv

/-- The rational division vertex decodes to rational division. -/
theorem decode_rationalLoopVertex (n : ℕ) : decode (rationalLoopVertex n) = rationalLoop n := by
  let e := functorNerveIso loop (Cat.of Ab)
  change nerveEquiv ((e.inv ≫ e.hom).app (op ⦋0⦌) (nerveEquiv.symm (rationalLoop n))) = _
  rw [e.inv_hom_id]
  exact nerveEquiv.apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The form of `no_filteredColimit` that only asks for the apex to be isomorphic to rational
division by `n > 1`. -/
theorem no_filteredColimit_of_iso {J : SSet.{1}} (hJ : IsKappaFiltered J Cardinal.aleph0.{1})
    {n : ℕ} (hn : 1 < n) (q : simplicialRightCone J ⟶ functionSpaceAb)
    (hq : Nonempty (HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
      HomotopyCategory.mk (rationalLoopVertex n)))
    (hf : ∀ v : J _⦋0⦌, Module.Finite ℤ
      (underlyingGroup ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v))) :
    ¬ IsColimitDiagram q := by
  intro hcol
  obtain ⟨I, hI, j, _, hj⟩ := exists_cofinal_filteredPoset hJ
  let : PartialOrder I := hI
  let e := functorNerveIso loop (Cat.of Ab)
  have : ((ihom (loop : SSet.{1})).obj (nerveFunctor.obj (Cat.of Ab))).Quasicategory :=
    quasicategory_ihom loop (nerve Ab)
  let q' := simplicialRightConeFunctor.map j ≫ q ≫ e.hom
  have hq' : IsColimitDiagram q' := by
    have hc := (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom) q).2 hcol
    exact (hj.isColimitDiagram_reindex_iff (q ≫ e.hom)).2 hc
  obtain ⟨F, c, hc⟩ := exists_ordinaryCocone q'
  have hpt : c.pt = decode (q.app (op ⦋0⦌) (simplicialRightConeVertex J)) := by
    have h := (nerveCoconeDiagram_inr c).symm
    change SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) =
      simplicialRightConePoint.app (nerve I) ≫ nerveCoconeDiagram c at h
    rw [hc] at h
    dsimp only [q'] at h
    have hv := congrArg (SSet.yonedaEquiv
      (X := nerve ((loop : SSet.{1}).HomotopyCategory ⥤ Ab)) (n := ⦋0⦌)) h
    have hv₀ := (SSet.yonedaEquiv
      (X := nerve ((loop : SSet.{1}).HomotopyCategory ⥤ Ab)) (n := ⦋0⦌)).apply_symm_apply
      (show (nerve ((loop : SSet.{1}).HomotopyCategory ⥤ Ab)) _⦋0⦌ from nerveEquiv.symm c.pt)
    have hv := hv₀.symm.trans hv
    simp only [SSet.yonedaEquiv_comp] at hv
    change nerveEquiv.symm c.pt = e.hom.app (op ⦋0⦌) (q.app (op ⦋0⦌)
      ((simplicialRightConeFunctor.map j).app (op ⦋0⦌) (simplicialRightConeVertex (nerve I)))) at hv
    rw [simplicialRightConeVertex_map] at hv
    exact (nerveEquiv.apply_symm_apply c.pt).symm.trans (congrArg nerveEquiv hv)
  obtain ⟨i⟩ := hq
  obtain ⟨α⟩ := nonempty_decode_iso i
  obtain ⟨hcol'⟩ := (isColimitDiagram_nerveCoconeDiagram_iff c).1 (hc.symm ▸ hq')
  refine not_isColimit_of_finite c hn
    (eqToIso hpt ≪≫ α ≪≫ eqToIso (decode_rationalLoopVertex n)) ?_ hcol'
  intro i
  have h := nerveCoconeDiagram_inl c
  rw [hc] at h
  dsimp only [q'] at h
  change simplicialRightConeDiagram.app (nerve I) ≫ (simplicialRightConeFunctor.map j ≫ q ≫ e.hom)
    = nerveMap F at h
  rw [← Category.assoc (simplicialRightConeDiagram.app (nerve I)),
    ← simplicialRightConeDiagram.naturality, Category.assoc] at h
  have hh := congrArg (fun f ↦ nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm i))) h
  have hF : nerveEquiv ((nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm i)) = F.obj i :=
    (congrArg nerveEquiv (nerveMap_app_mk₀ F i)).trans (nerveEquiv.apply_symm_apply _)
  have hh := hh.trans hF
  change decode ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌)
    (j.app (op ⦋0⦌) (nerveEquiv.symm i))) = F.obj i at hh
  rw [← hh]
  exact hf _

/-! ### The loop in two universes -/

/-- Raising the universe of the standard simplices. -/
private def stdSimplexULiftIso :
    SSet.stdSimplex.{0} ⋙ SSet.uliftFunctor.{1, 0} ≅ SSet.stdSimplex.{1} :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun x := ⟨x.down.down⟩
      invFun x := ⟨⟨x.down⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }) (fun _ ↦ rfl)) (fun _ ↦ rfl)

private instance : PreservesColimitsOfShape WalkingParallelPair SSet.uliftFunctor.{1, 0} := by
  unfold SSet.uliftFunctor
  infer_instance

/-- The finite loop in universe `0`, raised to universe `1`, is the finite loop in universe `1`. -/
def loopULiftIso : (SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0}) ≅ (loop : SSet.{1}) :=
  (PreservesCoequalizer.iso SSet.uliftFunctor.{1, 0} _ _).symm ≪≫
    HasColimit.isoOfNatIso (parallelPair.ext (stdSimplexULiftIso.app _) (stdSimplexULiftIso.app _)
      (stdSimplexULiftIso.hom.naturality _) (stdSimplexULiftIso.hom.naturality _))

/-! ### Finitely generated abelian groups -/

/-- A small model of the category of finitely generated abelian groups. -/
abbrev FG := SmallModel.{0} (FGModuleCat.{0} ℤ)

/-- The inclusion of the small model in abelian groups. -/
abbrev fgInclusion : FG ⥤ ModuleCat.{0} ℤ :=
  (equivSmallModel.{0} (FGModuleCat.{0} ℤ)).inverse ⋙ AbelianGroupIndCompletion.inclusion ℤ

/-- Abelian groups are the ordinary Ind-completion of the finitely generated ones, in the sense of
the recognition criterion `IsOrdinaryIndCompletion`. -/
theorem isOrdinaryIndCompletion_fgInclusion : IsOrdinaryIndCompletion fgInclusion := by
  refine IsOrdinaryIndCompletion.precomp ⟨inferInstance, inferInstance, fun X ↦ ?_, fun M ↦ ?_⟩ _
  · have : Module.Finite ℤ X.obj := X.property
    have : Module.FinitePresentation ℤ X.obj := Module.finitePresentation_of_finite ℤ X.obj
    exact AbelianGroupIndCompletion.isFinitelyPresentable_of_finitePresentation ℤ X.obj
  · exact ⟨_, inferInstance, inferInstance, AbelianGroupIndCompletion.submoduleDiagram ℤ M,
      (AbelianGroupIndCompletion.submoduleCocone ℤ M).ι,
      ⟨AbelianGroupIndCompletion.submoduleCoconeIsColimit ℤ M⟩⟩

/-- Raising the universe of the morphisms of abelian groups does not change the nerve. -/
private def nerveAbIso : nerve (ModuleCat.{0} ℤ) ≅ nerve Ab where
  hom := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }
  inv := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The quasicategory `Ind_ω(N(FG))` is equivalent to the nerve of the category of abelian groups,
compatibly with the Yoneda embedding on objects. -/
theorem exists_isCategoricalEquivalence_indObjects_nerve_fg :
    ∃ f : (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1}) ⟶ nerve Ab,
      SimplicialMap.IsCategoricalEquivalence f ∧
      ∀ X : FG, Nonempty (moduleDown.obj (nerveEquiv (f.app (op ⦋0⦌) (indObjectsNerveYoneda X))) ≅
        fgInclusion.obj X) := by
  obtain ⟨f, hf, hX⟩ :=
    isOrdinaryIndCompletion_fgInclusion.exists_isCategoricalEquivalence_indObjects_nerve
  exact ⟨f ≫ nerveAbIso.hom, hf.comp (.of_isIso _), hX⟩

/-! ### Transfer of the obstruction -/

/-- Let `Ψ : X ⟶ Fun(K, N(Ab))` be an equivalence and `F : Ind_ω(S) ⟶ X` an `ω`-continuous functor
which extends `j : S ⟶ X`. If every `Ψ(j(s))` has a finitely generated group at the loop vertex,
then rational division by `2` is not in the essential image of `F`. -/
private theorem not_essSurj_of_transfer {S : SSet.{0}} [S.Quasicategory] {X : SSet.{1}}
    [X.Quasicategory] (Ψ : X ⟶ functionSpaceAb) (hΨ : categoricalEquivalences Ψ)
    {F : (indObjects S Cardinal.aleph0.{1} : SSet.{1}) ⟶ X}
    (hF : IsSmallKappaContinuous.{1, 1, 0} F Cardinal.aleph0.{1})
    {j : (SSet.uliftFunctor.{1, 0}).obj S ⟶ X}
    (h : AreHomotopic (indYonedaEmbedding S Cardinal.aleph0.{1} Cardinal.isRegular_aleph0 ≫ F) j)
    (hj : ∀ s, Module.Finite ℤ (underlyingGroup (Ψ.app (op ⦋0⦌) (j.app (op ⦋0⦌) s)))) :
    ¬ (mapHomotopyCategory F).EssSurj := by
  intro hess
  have hκ : Cardinal.aleph0.{1}.IsRegular := Cardinal.isRegular_aleph0
  have : ((ihom (loop : SSet.{1})).obj (nerve Ab)).Quasicategory := quasicategory_ihom _ _
  have hΨess := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse Ψ).1 hΨ).1
  -- A preimage of rational division by `2`.
  obtain ⟨x₀, hx₀⟩ := HomotopyCategory.objEquiv.symm.surjective
    ((mapHomotopyCategory Ψ).objPreimage (HomotopyCategory.mk (rationalLoopVertex 2)))
  have e₀ : (mapHomotopyCategory Ψ).obj (HomotopyCategory.mk x₀) ≅
      HomotopyCategory.mk (rationalLoopVertex 2) :=
    eqToIso (congrArg (mapHomotopyCategory Ψ).obj hx₀) ≪≫
      (mapHomotopyCategory Ψ).objObjPreimageIso _
  obtain ⟨y, hy⟩ := HomotopyCategory.objEquiv.symm.surjective
    ((mapHomotopyCategory F).objPreimage (HomotopyCategory.mk x₀))
  have e₁ : (mapHomotopyCategory F).obj (HomotopyCategory.mk y) ≅ HomotopyCategory.mk x₀ :=
    eqToIso (congrArg (mapHomotopyCategory F).obj hy) ≪≫
      (mapHomotopyCategory F).objObjPreimageIso _
  -- The preimage is a small filtered colimit of objects of `S`, preserved by `F` and `Ψ`.
  obtain ⟨J, _, d, q, hJ, hd, hqy, hq⟩ := isSmallFilteredColimitOf_indYonedaEmbedding hκ y
  have hq' : IsColimitDiagram ((q ≫ F) ≫ Ψ) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences hΨ (q ≫ F)).2
      (hF.preserves_colimit hJ q hq)
  refine no_filteredColimit_of_iso hJ (n := 2) (by norm_num) ((q ≫ F) ≫ Ψ) ⟨?_⟩ (fun v ↦ ?_) hq'
  · have hv : q.app (op ⦋0⦌) (simplicialRightConeVertex J) = y :=
      (SSet.yonedaEquiv_comp _ q).symm.trans hqy
    have hapex : ((q ≫ F) ≫ Ψ).app (op ⦋0⦌) (simplicialRightConeVertex J) =
        Ψ.app (op ⦋0⦌) (F.app (op ⦋0⦌) y) := by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hv]
    rw [hapex]
    exact (mapHomotopyCategory Ψ).mapIso e₁ ≪≫ e₀
  · -- The vertices are isomorphic to the objects `Ψ(j(s))`.
    have hdv : (simplicialRightConeDiagram.app J ≫ (q ≫ F) ≫ Ψ).app (op ⦋0⦌) v =
        Ψ.app (op ⦋0⦌) ((indYonedaEmbedding S Cardinal.aleph0.{1} hκ ≫ F).app (op ⦋0⦌)
          (d.app (op ⦋0⦌) v)) := by
      rw [← Category.assoc, ← Category.assoc, hd]
      simp only [NatTrans.comp_app_apply]
    rw [hdv]
    obtain ⟨i⟩ := nonempty_vertex_iso h (d.app (op ⦋0⦌) v)
    exact module_finite_underlyingGroup_of_iso ((mapHomotopyCategory Ψ).mapIso i.symm) (hj _)

/-! ### The comparison for the finite loop -/

/-- The functor `Fun(K, N(FG)) ⟶ Fun(K, Ind_ω(N(FG)))` of HTT Proposition 5.3.5.15, for the finite
loop `K`. -/
abbrev loopIndEmbedding :
    (SSet.uliftFunctor.{1, 0}).obj ((ihom (loop : SSet.{0})).obj (nerve FG)) ⟶
      (ihom ((SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0}))).obj
        (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1}) :=
  indShapeEmbedding (nerve FG) Cardinal.isRegular_aleph0 (loop : SSet.{0})

private theorem indYonedaEmbedding_nerve_app
    (x : ((SSet.uliftFunctor.{1, 0}).obj (nerve FG)) _⦋0⦌) :
    (indYonedaEmbedding (nerve FG) Cardinal.aleph0.{1} Cardinal.isRegular_aleph0).app (op ⦋0⦌) x =
      indObjectsNerveYoneda (nerveEquiv x.down) := by
  have h' : (indYonedaEmbedding (nerve FG) Cardinal.aleph0.{1} Cardinal.isRegular_aleph0).app
      (op ⦋0⦌) x = printedIndYonedaVertex Cardinal.isRegular_aleph0 x.down :=
    Subtype.ext (printedIndYonedaVertex_ι Cardinal.isRegular_aleph0 x.down).symm
  rw [h']
  apply Subtype.ext
  exact (printedIndYonedaVertex_ι Cardinal.isRegular_aleph0 x.down).trans
    (congrArg printedYonedaVertex (nerveEquiv.symm_apply_apply x.down).symm)

/-- The diagrams in the image of the Yoneda embedding have finitely generated groups. -/
private theorem module_finite_underlyingGroup_loopIndEmbedding
    {f : (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1}) ⟶ nerve Ab}
    (hfX : ∀ X : FG, Nonempty (moduleDown.obj (nerveEquiv (f.app (op ⦋0⦌)
      (indObjectsNerveYoneda X))) ≅ fgInclusion.obj X))
    (w : ((SSet.uliftFunctor.{1, 0}).obj ((ihom (loop : SSet.{0})).obj (nerve FG))) _⦋0⦌) :
    Module.Finite ℤ (underlyingGroup ((((ihom _).map f ≫ (preIso loopULiftIso (nerve Ab)).hom)).app
      (op ⦋0⦌) (loopIndEmbedding.app (op ⦋0⦌) w))) := by
  have hκ : Cardinal.aleph0.{1}.IsRegular := Cardinal.isRegular_aleph0
  obtain ⟨p, hp⟩ := (functionSpaceVertexEquiv _ _).surjective
    ((simplicialULiftExpComparison.{0, 1} (loop : SSet.{0}) (nerve FG)).app (op ⦋0⦌) w)
  have hj : loopIndEmbedding.app (op ⦋0⦌) w =
      functionSpaceVertexEquiv _ _ (p ≫ indYonedaEmbedding (nerve FG) Cardinal.aleph0.{1} hκ) :=
    (congrArg (((ihom _).map (indYonedaEmbedding (nerve FG) Cardinal.aleph0.{1} hκ)).app
      (op ⦋0⦌)) hp.symm).trans (functionSpaceVertexEquiv_post p _)
  rw [hj, NatTrans.comp_app_apply, functionSpaceVertexEquiv_post]
  change Module.Finite ℤ (underlyingGroup (((pre loopULiftIso.inv).app (nerve Ab)).app (op ⦋0⦌)
    (functionSpaceVertexEquiv _ _ _)))
  rw [functionSpaceVertexEquiv_pre, underlyingGroup_functionSpaceVertexEquiv]
  let x := p.app (op ⦋0⦌) (loopULiftIso.inv.app (op ⦋0⦌) loopVertex)
  change Module.Finite ℤ (moduleDown.obj (nerveEquiv (f.app (op ⦋0⦌)
    ((indYonedaEmbedding (nerve FG) Cardinal.aleph0.{1} hκ).app (op ⦋0⦌) x))))
  rw [indYonedaEmbedding_nerve_app]
  obtain ⟨e⟩ := hfX (nerveEquiv x.down)
  have : Module.Finite ℤ (fgInclusion.obj (nerveEquiv x.down)) :=
    ((equivSmallModel.{0} (FGModuleCat.{0} ℤ)).inverse.obj (nerveEquiv x.down)).property
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- **HTT Warning 5.3.5.16.** Let `K` be the finite loop and `C` the nerve of a small model of the
category of finitely generated abelian groups. No `ω`-continuous functor
`F : Ind_ω(Fun(K, C)) ⟶ Fun(K, Ind_ω(C))` extending the Yoneda embedding
`Fun(K, C) ⟶ Fun(K, Ind_ω(C))` is essentially surjective. Rational division by `2` is not in its
essential image. -/
theorem not_essSurj_loopIndComparison
    {F : (indObjects ((ihom (loop : SSet.{0})).obj (nerve FG)) Cardinal.aleph0.{1} : SSet.{1}) ⟶
      (ihom ((SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0}))).obj
        (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1})}
    (hF : IsSmallKappaContinuous.{1, 1, 0} F Cardinal.aleph0.{1})
    (h : AreHomotopic (indYonedaEmbedding _ Cardinal.aleph0.{1} Cardinal.isRegular_aleph0 ≫ F)
      loopIndEmbedding) :
    ¬ (mapHomotopyCategory F).EssSurj := by
  obtain ⟨f, hf, hfX⟩ := exists_isCategoricalEquivalence_indObjects_nerve_fg
  have : ((ihom ((SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0}))).obj
      (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1})).Quasicategory :=
    quasicategory_ihom _ _
  exact not_essSurj_of_transfer _ (categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.ihom_map
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).1 hf) _)
    (categoricalEquivalences.of_isIso _)) hF h (module_finite_underlyingGroup_loopIndEmbedding hfX)

/-- Hence no `ω`-continuous extension of the Yoneda embedding `Fun(K, C) ⟶ Fun(K, Ind_ω(C))` is a
categorical equivalence. -/
theorem not_categoricalEquivalences_loopIndComparison
    {F : (indObjects ((ihom (loop : SSet.{0})).obj (nerve FG)) Cardinal.aleph0.{1} : SSet.{1}) ⟶
      (ihom ((SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0}))).obj
        (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1})}
    (hF : IsSmallKappaContinuous.{1, 1, 0} F Cardinal.aleph0.{1})
    (h : AreHomotopic (indYonedaEmbedding _ Cardinal.aleph0.{1} Cardinal.isRegular_aleph0 ≫ F)
      loopIndEmbedding) :
    ¬ categoricalEquivalences F := by
  intro hF'
  have : ((ihom ((SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0}))).obj
      (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1})).Quasicategory :=
    quasicategory_ihom _ _
  exact not_essSurj_loopIndComparison hF h
    ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).1 hF').1

/-- **HTT Warning 5.3.5.16**, with the comparison functor. For the finite loop `K`, the functor
`Fun(K, C) ⟶ Fun(K, Ind_ω(C))` extends to an `ω`-continuous functor
`Ind_ω(Fun(K, C)) ⟶ Fun(K, Ind_ω(C))`, and no such extension is an equivalence. -/
theorem exists_loopIndComparison_not_categoricalEquivalences :
    ∃ F : (indObjects ((ihom (loop : SSet.{0})).obj (nerve FG)) Cardinal.aleph0.{1} : SSet.{1}) ⟶
        (ihom ((SSet.uliftFunctor.{1, 0}).obj (loop : SSet.{0}))).obj
          (indObjects (nerve FG) Cardinal.aleph0.{1} : SSet.{1}),
      IsSmallKappaContinuous.{1, 1, 0} F Cardinal.aleph0.{1} ∧
        AreHomotopic (indYonedaEmbedding _ Cardinal.aleph0.{1} Cardinal.isRegular_aleph0 ≫ F)
          loopIndEmbedding ∧ ¬ categoricalEquivalences F := by
  obtain ⟨F, hF, h⟩ := exists_isSmallKappaContinuous_extension_indShapeEmbedding (nerve FG)
    (Cardinal.isRegular_aleph0 : Cardinal.aleph0.{1}.IsRegular) (loop : SSet.{0})
  exact ⟨F, hF, h, not_categoricalEquivalences_loopIndComparison hF h⟩

end FiniteLoopIndObstruction

end

end HigherToposTheory
