module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveLimitReflection
public import HigherToposTheory.Chapter1.DiagramModelPostcomposition
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.InjectiveDiagramModel

/-!
# Quillen change of model for the cones in HTT A.3.6.15

With the orientation of printed p. 903, `L : N ⥤ M` is left Quillen and
`M` is the original (not necessarily simplicial) category. We use `G` on
functorial fibrant replacements. The comparison uses the original legs,
not a choice of unrelated diagrams in the homotopy categories.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite

universe u v w v' w'

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {M : Type v} [Category.{w} M] [ModelCategory M]
  {N : Type v'} [Category.{w'} N] [ModelCategory N]
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G}
  (q : IsQuillenAdjunction adj) (eqv : q.WeakEquivalenceCriterion)

include eqv in
/-- Detect a weak equivalence on fibrant objects by transposing a cofibrant
replacement of the image of the source and its composite with the map. -/
theorem weakEquivalence_of_rightQuillen_map {X Y : M} [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) (hf : WeakEquivalence (G.map f)) : WeakEquivalence f := by
  let d := factorizationData (cofibrations N) (trivialFibrations N) (initial.to (G.obj X))
  let := (isCofibrant_iff_of_isInitial d.i initialIsInitial).2 ((cofibration_iff _).2 d.hi)
  let hp := ((mem_trivialFibrations_iff _).1 d.hp).2
  let := (eqv _ _ d.p).1 hp
  have h := (eqv _ _ (d.p ≫ G.map f)).1 inferInstance
  rw [adj.homEquiv_naturality_right_symm] at h
  exact (weakEquivalence_precomp_iff _ _).1 h

variable [IsLocallyPresentable.{u} M]
  {I T : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} T]
  (hI : I.rlp = trivialFibrations M) (hT : T.rlp = fibrations M)
  [IsLocallyPresentable.{u} N]
  {I' T' : MorphismProperty N} [IsSmall.{u} I'] [IsSmall.{u} T']
  (hI' : I'.rlp = trivialFibrations N) (hT' : T'.rlp = fibrations N)
  {J : Type u} [SmallCategory J]

/-- The natural unit on the original diagram, before applying `G`. -/
def toFibReplacement : 𝟭 M ⟶ fibReplacement hT :=
  EnrichedModel.toReplacement (fibFactor hT)

theorem toFibReplacement_weakEquivalence (X : M) :
    WeakEquivalence ((toFibReplacement hT).app X) :=
  EnrichedModel.toReplacement_weakEquivalence (fibFactor hT) X

theorem fibReplacement_fibrant (X : M) : IsFibrant ((fibReplacement hT).obj X) :=
  EnrichedModel.replacement_fibrant (fibFactor hT) X

include eqv in
omit [IsLocallyPresentable.{u} N] in
/-- The functor used on the original model both preserves and reflects weak
 equivalences, without a fibrancy restriction on its input. -/
theorem weakEquivalence_quillen_map_iff {X Y : M} (f : X ⟶ Y) :
    WeakEquivalence ((fibReplacement hT ⋙ G).map f) ↔ WeakEquivalence f := by
  let := toFibReplacement_weakEquivalence hT X
  let := toFibReplacement_weakEquivalence hT Y
  let := fibReplacement_fibrant hT X
  let := fibReplacement_fibrant hT Y
  constructor
  · intro hf
    let := weakEquivalence_of_rightQuillen_map q eqv ((fibReplacement hT).map f) hf
    exact weakEquivalence_of_postcomp_of_fac ((toFibReplacement hT).naturality f)
  · intro hf
    let : WeakEquivalence ((𝟭 M).map f) := hf
    let := weakEquivalence_of_precomp_of_fac ((toFibReplacement hT).naturality f).symm
    exact q.map_fibrant_weakEquivalence ((fibReplacement hT).map f)

section Injective

variable [HasLimitsOfShape J M] [HasLimitsOfShape J N] {F : J ⥤ M}

include eqv hI hT hI' hT' in
set_option backward.isDefEq.respectTransparency false in
/-- The derived right adjoint reflects homotopy limits of the given cone.
Use the *same* injective replacement on both sides of the adjunction. -/
theorem isHomotopyLimit_of_quillen_map (c : Cone F)
    (hc : IsHomotopyLimit ((fibReplacement hT ⋙ G).mapCone c)) : IsHomotopyLimit c := by
  let R := fibReplacement hT
  let η := toFibReplacement hT
  obtain ⟨S⟩ := exists_injectiveFibrantReplacement hI hT (F ⋙ R)
  let U : InjectiveFibrantReplacement F :=
    ⟨S.diagram, Functor.whiskerLeft F η ≫ S.hom,
      (diagramWeakEquivalences_iff _).2 (fun j ↦ by
        let := toFibReplacement_weakEquivalence hT (F.obj j)
        let := (diagramWeakEquivalences_iff _).1 S.weakEquivalence j
        change WeakEquivalence ((toFibReplacement hT).app (F.obj j) ≫ S.hom.app j)
        infer_instance), S.fibrant⟩
  obtain ⟨A, _, _, _, _, hC, hW, hFib, _⟩ := exists_injectiveDiagramModelCategory J M I T hI hT
  obtain ⟨B, _, _, _, _, hC', hW', hFib', _⟩ := exists_injectiveDiagramModelCategory J N I' T' hI' hT'
  let : ModelCategory (J ⥤ M) := A
  let : ModelCategory (J ⥤ N) := B
  let : IsFibrant S.diagram := by
    rw [isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst J terminalIsTerminal),
      fibration_iff, hFib]
    exact S.fibrant
  let qJ := isQuillenAdjunction_postcomposition_injective q hW' hW hC' hC
  have hV : IsInjectivelyFibrant (S.diagram ⋙ G) := by
    unfold IsInjectivelyFibrant
    rw [← hFib', ← fibration_iff, ← isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst J terminalIsTerminal)]
    exact qJ.isFibrant_obj S.diagram
  let V : InjectiveFibrantReplacement (F ⋙ R ⋙ G) :=
    ⟨S.diagram ⋙ G, Functor.whiskerRight S.hom G,
      (diagramWeakEquivalences_iff _).2 (fun j ↦ by
        let : IsFibrant ((F ⋙ R).obj j) := fibReplacement_fibrant hT _
        let : IsFibrant (S.diagram.obj j) := (isFibrant_iff _).2 ((projectiveFibrations_iff _).1
          (injectiveFibrations_le_projectiveFibrations J M _ S.fibrant) j)
        let := (diagramWeakEquivalences_iff _).1 S.weakEquivalence j
        exact q.map_fibrant_weakEquivalence (S.hom.app j)), hV⟩
  have hv := (isHomotopyLimit_iff_of_injectiveReplacement hI' hT' _ V).1 hc
  let := adj.isRightAdjoint
  let e := preservesLimitIso G S.diagram
  let f := S.comparison (R.mapCone c)
  have hmap : G.map f ≫ e.hom = V.comparison ((R ⋙ G).mapCone c) := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, preservesLimitIso_hom_π, ← G.map_comp]
    dsimp only [f, InjectiveFibrantReplacement.comparison]
    rw [limit.lift_π, limit.lift_π]
    exact G.map_comp _ _
  let : IsFibrant (R.mapCone c).pt := fibReplacement_fibrant hT c.pt
  let : IsFibrant (limit S.diagram) := (isQuillenAdjunction_constLim_injective hC hW).isFibrant_obj _
  let hf := weakEquivalence_of_rightQuillen_map q eqv f (weakEquivalence_of_postcomp_of_fac hmap)
  let := toFibReplacement_weakEquivalence hT c.pt
  refine ⟨U, ?_⟩
  have hu : U.comparison c = η.app c.pt ≫ f := by
    apply limit.hom_ext
    intro j
    dsimp only [f, InjectiveFibrantReplacement.comparison]
    rw [limit.lift_π, Category.assoc, limit.lift_π]
    change c.π.app j ≫ η.app (F.obj j) ≫ S.hom.app j = η.app _ ≫ R.map _ ≫ _
    rw [← Category.assoc, ← Category.assoc, ← η.naturality]
    rfl
  rw [hu]
  infer_instance

end Injective

section Projective

variable [HasColimitsOfShape J M] {F : J ⥤ M}

include hI hT in
set_option backward.isDefEq.respectTransparency false in
/-- Independence of the projectively cofibrant weak replacement in (iv).
Neither replacement map has to be a fibration. -/
theorem ModelIsHomotopyColimit.desc_of_projective {c : Cocone F}
    (hc : ModelIsHomotopyColimit c) {P : J ⥤ M} (p : P ⟶ F)
    (hP : ProjectivelyCofibrant P) (hp : diagramWeakEquivalences J M p) :
    WeakEquivalence (colimit.desc P ((Cocone.precompose p).obj c)) := by
  obtain ⟨A, a, hA, ha, hdesc⟩ := hc
  let : ModelCategory (J ⥤ M) := projectiveDiagramModelCategory J M I T hI hT
  obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes I T hI hT (J := J)
  let Q := isQuillenAdjunction_colimConst_projective hF hW
  let : IsCofibrant A := by rw [isCofibrant_iff, cofibration_iff, hC]; exact hA
  let : IsCofibrant P := by rw [isCofibrant_iff, cofibration_iff, hC]; exact hP
  let : WeakEquivalence a := (weakEquivalence_iff _).2 (hW.symm ▸ ha)
  let : WeakEquivalence p := (weakEquivalence_iff _).2 (hW.symm ▸ hp)
  let d := factorizationData (cofibrations (J ⥤ M)) (trivialFibrations (J ⥤ M)) a
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff _).1 d.hp
  let := (cofibration_iff _).2 d.hi
  let := isCofibrant_of_cofibration d.i
  let := weakEquivalence_of_postcomp_of_fac d.fac
  let := Q.map_weakEquivalence_of_cofibrant d.i
  let sq : CommSq (initial.to _) (initial.to P) d.p p := ⟨initial.hom_ext _ _⟩
  let := weakEquivalence_of_postcomp_of_fac sq.fac_right
  let := Q.map_weakEquivalence_of_cofibrant sq.lift
  let t := colimit.desc d.Z ((Cocone.precompose d.p).obj c)
  have fac {D : J ⥤ M} (f : D ⟶ d.Z) (g : D ⟶ F) (e : f ≫ d.p = g) :
      colim.map f ≫ t = colimit.desc D ((Cocone.precompose g).obj c) := by
    apply colimit.hom_ext
    intro j
    dsimp only [t]
    rw [colimit.ι_map_assoc, colimit.ι_desc, colimit.ι_desc]
    change f.app j ≫ d.p.app j ≫ c.ι.app j = g.app j ≫ c.ι.app j
    rw [← Category.assoc, ← NatTrans.comp_app, e]
  let := weakEquivalence_of_precomp_of_fac (fac d.i a d.fac)
  rw [← fac sq.lift p sq.fac_right]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the replaced cocone uses the replacement unit at
its apex, with the naturality equation on every original leg. -/
theorem ModelIsHomotopyColimit.fibReplacement_map {c : Cocone F}
    (hc : ModelIsHomotopyColimit c) : ModelIsHomotopyColimit ((fibReplacement hT).mapCocone c) := by
  obtain ⟨A, a, hA, ha, hdesc⟩ := hc
  let η := toFibReplacement hT
  let t := a ≫ Functor.whiskerLeft F η
  refine ⟨A, t, hA, (diagramWeakEquivalences_iff _).2 (fun j ↦ ?_), ?_⟩
  · let := (diagramWeakEquivalences_iff _).1 ha j
    let := toFibReplacement_weakEquivalence hT (F.obj j)
    change WeakEquivalence (a.app j ≫ (toFibReplacement hT).app (F.obj j))
    infer_instance
  · have e : colimit.desc A ((Cocone.precompose t).obj ((fibReplacement hT).mapCocone c)) =
        colimit.desc A ((Cocone.precompose a).obj c) ≫ η.app c.pt := by
      apply colimit.hom_ext
      intro j
      rw [colimit.ι_desc, colimit.ι_desc_assoc]
      change (a.app j ≫ η.app _) ≫ (fibReplacement hT).map (c.ι.app j) =
        (a.app j ≫ c.ι.app j) ≫ η.app _
      rw [Category.assoc, Category.assoc, ← η.naturality]
      rfl
    let := toFibReplacement_weakEquivalence hT c.pt
    rw [e]
    infer_instance

variable [HasColimitsOfShape J N]

set_option backward.isDefEq.respectTransparency false in
omit [HasColimitsOfShape J M] [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N] [ModelCategory N] [ModelCategory M] in
/-- The adjoint of the comparison from the colimit is the comparison for
`L P`, via the canonical colimit isomorphism. -/
theorem transposed_colimit_desc (adj : L ⊣ G) [PreservesColimitsOfShape J L]
    (c : Cocone F) {P : J ⥤ N} [HasColimit (P ⋙ L)] (p : P ⟶ F ⋙ G) :
    (preservesColimitIso L P).inv ≫ (adj.homEquiv (colimit P) c.pt).symm
      (colimit.desc P ((Cocone.precompose p).obj (G.mapCocone c))) =
    colimit.desc (P ⋙ L) ((Cocone.precompose
      (((adj.whiskerRight J).homEquiv P F).symm p)).obj c) := by
  apply colimit.hom_ext
  intro j
  rw [ι_preservesColimitIso_inv_assoc, ← adj.homEquiv_naturality_left_symm,
    colimit.ι_desc, colimit.ι_desc]
  change (adj.homEquiv _ _).symm (p.app j ≫ G.map (c.ι.app j)) =
    (((adj.whiskerRight J).homEquiv P F).symm p).app j ≫ c.ι.app j
  rw [postcomposition_homEquiv_symm_app, adj.homEquiv_naturality_right_symm]

include eqv hI hT hI' hT' in
set_option backward.isDefEq.respectTransparency false in
/-- The right Quillen equivalence preserves the given homotopy colimit on
fibrant inputs. The projective replacement is made *after* applying `G`. -/
theorem ModelIsHomotopyColimit.rightQuillen_map {c : Cocone F}
    (hc : ModelIsHomotopyColimit c) (hF : ∀ j, IsFibrant (F.obj j)) [IsFibrant c.pt] :
    ModelIsHomotopyColimit (G.mapCocone c) := by
  let : ModelCategory (J ⥤ M) := projectiveDiagramModelCategory J M I T hI hT
  let : ModelCategory (J ⥤ N) := projectiveDiagramModelCategory J N I' T' hI' hT'
  obtain ⟨hFib, hW, hC⟩ := projectiveDiagramModelCategory_classes I T hI hT (J := J)
  obtain ⟨hFib', hW', hC'⟩ := projectiveDiagramModelCategory_classes I' T' hI' hT' (J := J)
  let d := factorizationData (cofibrations (J ⥤ N)) (trivialFibrations (J ⥤ N))
    (initial.to (F ⋙ G))
  let : IsCofibrant d.Z := (isCofibrant_iff_of_isInitial d.i initialIsInitial).2
    ((cofibration_iff _).2 d.hi)
  have hp : diagramWeakEquivalences J N d.p := hW' ▸ d.hp.2
  have hP : ProjectivelyCofibrant d.Z := by
    have h : IsCofibrant d.Z := inferInstance
    rw [isCofibrant_iff, cofibration_iff] at h
    exact hC'.le _ h
  refine ⟨d.Z, d.p, hP, hp, ?_⟩
  let qJ := isQuillenAdjunction_postcomposition_projective q hW' hW hFib' hFib
  let a := ((adj.whiskerRight J).homEquiv d.Z F).symm d.p
  have ha : diagramWeakEquivalences J M a := by
    rw [diagramWeakEquivalences_iff]
    intro j
    let : HasLimitsOfSize.{u,u} N := hasLimitsOfSize_of_isLocallyPresentable
    have hinit := (isCofibrant_iff_of_isInitial ((Functor.isInitialConst J initialIsInitial).to d.Z) (Functor.isInitialConst J initialIsInitial)).1
      (inferInstance : IsCofibrant d.Z)
    rw [cofibration_iff] at hinit
    let : IsCofibrant (d.Z.obj j) := (isCofibrant_iff _).2 ((injectiveCofibrations_iff _).1
      (projectiveCofibrations_le_injectiveCofibrations _ (hC'.le _ hinit)) j)
    dsimp only [a]
    rw [postcomposition_homEquiv_symm_app]
    exact (eqv _ _ _).1 ((diagramWeakEquivalences_iff _).1 hp j)
  have hl : ProjectivelyCofibrant (d.Z ⋙ L) := by
    let : IsCofibrant (d.Z ⋙ L) := qJ.isCofibrant_obj d.Z
    rw [isCofibrant_iff, cofibration_iff, hC] at this
    exact this
  let : IsCofibrant (colimit d.Z) := (isQuillenAdjunction_colimConst_projective hFib' hW').isCofibrant_obj d.Z
  let := adj.isLeftAdjoint
  apply (eqv (colimit d.Z) c.pt _).2
  have h := hc.desc_of_projective hI hT a hl ha
  exact (weakEquivalence_precomp_iff (preservesColimitIso L d.Z).inv _).1
    (by rw [transposed_colimit_desc adj c d.p]; exact h)

include eqv hI hT hI' hT' in
/-- Preservation of (iv) by the functor on the original category. -/
theorem ModelIsHomotopyColimit.quillen_map {c : Cocone F} (hc : ModelIsHomotopyColimit c) :
    ModelIsHomotopyColimit ((fibReplacement hT ⋙ G).mapCocone c) := by
  let : IsFibrant ((fibReplacement hT).mapCocone c).pt := fibReplacement_fibrant hT _
  exact (hc.fibReplacement_map hT).rightQuillen_map q eqv hI hT hI' hT'
    (fun _ ↦ fibReplacement_fibrant hT _)

end Projective

/-- Counit on the original objects, computed by transposing the projection
from the cofibrant replacement of `G (R X)`. -/
def quillenComparison (adj : L ⊣ G) :
    (fibReplacement hT ⋙ G ⋙ cofReplacement hI') ⋙ L ⟶ fibReplacement hT :=
  ((adj.whiskerRight M).homEquiv _ (fibReplacement hT)).symm
    (Functor.whiskerLeft (fibReplacement hT ⋙ G) (cofProjection hI'))

/-- Pointwise formula; the whiskering category `M` need not be small. -/
theorem quillenComparison_app (adj : L ⊣ G) (X : M) :
    (quillenComparison hT hI' adj).app X =
      (adj.homEquiv _ ((fibReplacement hT).obj X)).symm
        ((cofProjection hI').app (G.obj ((fibReplacement hT).obj X))) := by
  rw [quillenComparison, Adjunction.homEquiv_counit, NatTrans.comp_app,
    Adjunction.homEquiv_counit, Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
    Adjunction.whiskerRight_counit_app_app]
  rfl

/-- The ordinary adjunction unit followed by the image of the comparison
is exactly the projection, including on the apex of either original cone. -/
theorem unit_quillenComparison (adj : L ⊣ G) (X : M) :
    adj.unit.app ((cofReplacement hI').obj (G.obj ((fibReplacement hT).obj X))) ≫
      G.map ((quillenComparison hT hI' adj).app X) =
        (cofProjection hI').app (G.obj ((fibReplacement hT).obj X)) := by
  change adj.homEquiv _ _ ((quillenComparison hT hI' adj).app X) = _
  rw [quillenComparison_app]
  exact Equiv.apply_symm_apply _ _

include eqv in
/-- Thus the original diagram has a natural weak-equivalence zigzag to
the left adjoint of the cofibrant replacement of its derived image. -/
theorem quillenComparison_weakEquivalence (X : M) :
    WeakEquivalence ((quillenComparison hT hI' adj).app X) := by
  let := fibReplacement_fibrant hT X
  let := cofReplacement_cofibrant hI' (G.obj ((fibReplacement hT).obj X))
  rw [quillenComparison_app]
  exact (eqv _ _ _).1 (cofProjection_trivial hI' _).2

end

noncomputable section

open SSet
open scoped Simplicial

variable {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [Category.{u} N] [ModelCategory N] {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G}
  (q : IsQuillenAdjunction adj) (eqv : q.WeakEquivalenceCriterion)
  [IsLocallyPresentable.{u} M]
  {I T : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} T]
  (hI : I.rlp = trivialFibrations M) (hT : T.rlp = fibrations M)
  [IsLocallyPresentable.{u} N]
  {I' T' : MorphismProperty N} [IsSmall.{u} I'] [IsSmall.{u} T']
  (hI' : I'.rlp = trivialFibrations N) (hT' : T'.rlp = fibrations N)
  [EnrichedOrdinaryCategory SSet.{u} N]

/-- Realize the original model, using the right adjoint on fibrant
replacements and the coherent nerve of bifibrant objects of `N`. -/
def quillenRealization (G : M ⥤ N) : ModelNerve.{u+1,u,u} M ⟶ modelBifibrantNerve.{u,u+1,u} N :=
  nerveMap (AsSmall.down ⋙ (fibReplacement hT ⋙ G) ⋙ AsSmall.up) ≫ bifibrantRealization hI' hT'

include eqv in
set_option backward.isDefEq.respectTransparency false in
/-- The realization into the simplicial model detects weak equivalences of
 the original model, independently of the two cone recognition tests. -/
theorem quillenRealization_isIso_iff (hN : IsSimplicialModelCategory.{u} N)
    {X Y : M} (f : X ⟶ Y) :
    IsIso (HomotopyCategory.homMk (Edge.mk' ((quillenRealization hT hI' hT' G).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map f))))) ↔ WeakEquivalence f := by
  rw [quillenRealization, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₁]
  exact (bifibrantRealization_isIso_iff hI' hT' hN ((fibReplacement hT ⋙ G).map f)).trans
    (weakEquivalence_quillen_map_iff q eqv hT f)

/-- A strict equality, also valid for the diagrams on the opposite and on
the evaluation index. -/
theorem realizeFunctor_quillenRealization {J : Type (u + 1)} [SmallCategory J] (F : J ⥤ M) :
    realizeFunctor.{u+1,u,u} F (quillenRealization hT hI' hT' G) =
      realizeFunctor.{u+1,u,u} (F ⋙ fibReplacement hT ⋙ G) (bifibrantRealization hI' hT') := by
  rw [realizeFunctor, quillenRealization, ← Category.assoc, nerveMap_comp_nerveMap]
  rfl

include eqv hI in
set_option backward.isDefEq.respectTransparency false in
/-- Change of model in the first paragraph of the proof on p. 903, for the
presentation of the original cones. Only `N` needs a simplicial structure. -/
theorem ModelPresentation.of_quillenEquivalence (hN : IsSimplicialModelCategory.{u} N)
    (colimTest : OriginalModelSmallColimits.ProjectiveColimitNerveTest N)
    (limTest : OriginalModelSmallColimits.InjectiveLimitNerveTest N) :
    ModelPresentation.{u,u+1,u,u} (quillenRealization hT hI' hT' G) := by
  let H := fibReplacement hT ⋙ G
  let P := ModelPresentation.of_nerveTests hI' hT' hN colimTest limTest
  let : HasLimitsOfSize.{u,u} N := hasLimitsOfSize_of_isLocallyPresentable
  constructor
  · intro A _ _ _ Y h
    rw [realizeFunctor_quillenRealization]
    exact P.preserves A (Y ⋙ H) (h.quillen_map q eqv hI hT hI' hT')
  · intro A _ _ _ Z h
    rw [realizeFunctor_quillenRealization] at h
    exact isHomotopyLimit_of_quillen_map q eqv hI hT hI' hT' (topCone Z)
      (P.reflects A (Z ⋙ H) h)

include eqv hI in
/-- Cone transfer for the literal input `d`, before any change of diagrams. -/
theorem ModelConeTransfer.of_quillenEquivalence (hN : IsSimplicialModelCategory.{u} N)
    (colimTest : OriginalModelSmallColimits.ProjectiveColimitNerveTest N)
    (limTest : OriginalModelSmallColimits.InjectiveLimitNerveTest N)
    {A : Type u} [PartialOrder A] [OrderTop A]
    [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    (d : ModelDiagram A M) :
    ModelConeTransfer.{u,u+1,u,u} d (quillenRealization hT hI' hT' G) :=
  (ModelPresentation.of_quillenEquivalence q eqv hI hT hI' hT' hN colimTest limTest).transfer d

end

noncomputable section

open SSet
open scoped Simplicial

variable {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M]
  [Category.{u} N] [ModelCategory N] {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G}
  [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]
  [EnrichedOrdinaryCategory SSet.{u} N]

/-- The presentation step of HTT A.3.6.15, with the original generators
extracted from the printed hypotheses. The same realization detects weak
 equivalences, transfers (iv), and reduces the conclusion to the limit of
 the literal realized `Z`. Only the simplicial model needs nerve tests. -/
theorem ModelHypotheses.exists_quillenPresentation
    {A : Type u} [PartialOrder A] [OrderTop A]
    [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    {d : ModelDiagram A M} (H : ModelHypotheses.{u,u+1,u,u} d)
    (q : IsQuillenAdjunction adj) (eqv : q.WeakEquivalenceCriterion)
    {I' T' : MorphismProperty N} [IsSmall.{u} I'] [IsSmall.{u} T']
    (hI' : I'.rlp = trivialFibrations N) (hT' : T'.rlp = fibrations N)
    (hN : IsSimplicialModelCategory.{u} N)
    (colimTest : OriginalModelSmallColimits.ProjectiveColimitNerveTest N)
    (limTest : OriginalModelSmallColimits.InjectiveLimitNerveTest N) :
    ∃ (T : MorphismProperty M) (s : IsSmall.{u} T) (hT : T.rlp = fibrations M),
      letI := s
      let r := quillenRealization hT hI' hT' G
      (modelBifibrantNerve.{u,u+1,u} N).Quasicategory ∧
      (∀ ⦃X Y : M⦄ (f : X ⟶ Y), IsIso (HomotopyCategory.homMk (Edge.mk'
        (r.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))))) ↔ WeakEquivalence f) ∧
      ModelPresentation.{u,u+1,u,u} r ∧
      IsColimitDiagram (topChart.{u,u+1} ≫ ModelDiagram.realizedY.{u,u+1,u,u} d r) ∧
      (IsLimitDiagram (topChartOp.{u,u+1} ≫ ModelDiagram.realizedZ.{u,u+1,u,u} d r) →
        IsHomotopyLimit d.zCone) := by
  obtain ⟨I, T, _, s, hI, hT⟩ := H.generators
  let P := ModelPresentation.of_quillenEquivalence q eqv hI hT hI' hT' hN colimTest limTest
  let C := P.transfer d
  exact ⟨T, s, hT, bifibrantNerve_quasicategory.{u,u+1,u,0} N hN,
    fun _ _ f ↦ quillenRealization_isIso_iff q eqv hT hI' hT' hN f, P,
    C.preserves H.colimit, C.reflects⟩

end

end HigherToposTheory.WeakExponentialLimit
