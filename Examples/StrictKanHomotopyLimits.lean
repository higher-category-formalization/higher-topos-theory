module

import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all LeanFormalizations.Quasicategories.NerveJoin
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.StrictKanHomotopyColimits
import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import HigherToposTheory.Chapter7.SieveDescentSections
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj

/-!
# Homotopy fixed points and homotopy quotients of group actions

Let `G` be a nontrivial group.

* `G` acts by left multiplication on `translationNerve G`, a contractible Kan complex. The strict
  fixed points are empty, and the empty strict limit cone is not a limit diagram in `spaces`.
* The free diagram on `nerve (SingleObj G)` has contractible Kan values. Its cocone with vertex
  `nerve (SingleObj G)` is a colimit diagram in `spaces`.
* The strict colimit of the constant diagram at the point is the point. Its cocone is not a
  colimit diagram in `spaces`.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet HigherToposTheory
open HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

namespace StrictKanHomotopyLimitExamples

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance : simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- The nerve of a groupoid is a Kan complex. -/
private theorem kanComplex_nerve (A : Type) [SmallCategory A] [IsGroupoid A] :
    (nerve A).KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, ⟨fun {x y} f ↦ ?_⟩⟩
  let e : (nerve A).HomotopyCategory ≌ A :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of A))
  have : IsIso (e.functor.map f) := IsGroupoid.all_isIso (C := A) _
  exact isIso_of_reflects_iso f e.functor

private theorem weakEquivalence_of_contractible {X Y : SSet} (hX : IsWeaklyContractible X)
    (hY : IsWeaklyContractible Y) (f : X ⟶ Y) : simplicialGeometricWeakEquivalences f := by
  have hp : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from Y) := hY
  refine simplicialGeometricWeakEquivalences.of_postcomp _ _ hp ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) (stdSimplex.isTerminalObj₀.from X)]
  exact hX

variable (G : Type)

/-! ### Homotopy fixed points -/

/-- The nerve of the groupoid with object set `G` and one arrow between any two objects. -/
abbrev translationNerve : SSet := nerve (Codiscrete G)

private theorem translationNerve_kan : (translationNerve G).KanComplex :=
  have : IsGroupoid (Codiscrete G) := ⟨fun {x y} _ ↦ (Codiscrete.iso x y).isIso_hom⟩
  kanComplex_nerve _

variable [Group G]

private theorem translationNerve_contractible : IsWeaklyContractible (translationNerve G) :=
  isWeaklyContractible_nerve_of_isTerminal (c := (⟨1⟩ : Codiscrete G))
    (IsTerminal.ofUniqueHom (fun x ↦ (Codiscrete.iso x _).hom) fun _ _ ↦ rfl)

/-- Left multiplication by an element of the group. -/
def translation (g : G) : Codiscrete G ⥤ Codiscrete G where
  obj x := ⟨g * x.as⟩
  map _ := ()

/-- The action of `G` on `translationNerve G` by left multiplication. -/
def action : SingleObj G ⥤ SSet where
  obj _ := translationNerve G
  map g := nerveMap (translation G g)
  map_id _ := by
    have h : translation G 1 = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun x ↦ Codiscrete.ext (one_mul x.as)) fun _ _ _ ↦ rfl
    change nerveMap (translation G 1) = _
    rw [h]
    rfl
  map_comp {x y z} g h := by
    have e : translation G (h * g) = translation G g ⋙ translation G h :=
      CategoryTheory.Functor.ext (fun x ↦ Codiscrete.ext (mul_assoc h g x.as)) fun _ _ _ ↦ rfl
    change nerveMap (translation G (h * g)) = _
    rw [e]
    rfl

/-- The empty simplicial set, as the nerve of the empty category. -/
abbrev emptyNerve : SSet := nerve (Discrete PEmpty.{1})

private theorem empty_elim {d} (x : emptyNerve.obj d) : False := (x.obj 0).as.elim

private def emptyIsInitial : IsInitial emptyNerve :=
  IsInitial.ofUniqueHom
    (fun _ ↦ { app _ := ↾fun x ↦ (empty_elim x).elim
               naturality _ _ _ := by ext x; exact (empty_elim x).elim })
    fun _ _ ↦ by ext _ x; exact (empty_elim x).elim

private theorem emptyNerve_kan : emptyNerve.KanComplex := kanComplex_nerve _

/-- The empty cone over the action. -/
def fixedPoints : Cone (action G) where
  pt := emptyNerve
  π := { app _ := emptyIsInitial.to _, naturality _ _ _ := emptyIsInitial.hom_ext _ _ }

/-- The vertices of a cone over the action are strict fixed points, so there are none. -/
private theorem no_fixedPoints [Nontrivial G] (s : Cone (action G)) {d} (x : s.pt.obj d) :
    False := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (s.w (show SingleObj.star G ⟶ SingleObj.star G from g)) d) x
  have h' : g * (((s.π.app (SingleObj.star G)).app d x).obj 0).as =
      (((s.π.app (SingleObj.star G)).app d x).obj 0).as :=
    congrArg (fun y : ComposableArrows (Codiscrete G) d.unop.len ↦ (y.obj 0).as) h
  exact hg (mul_eq_right.1 h')

/-- For a nontrivial group the empty cone is the strict limit of the action. -/
def fixedPointsIsLimit [Nontrivial G] : IsLimit (fixedPoints G) where
  lift s := { app _ := ↾fun x ↦ (no_fixedPoints G s x).elim
              naturality _ _ _ := by ext x; exact (no_fixedPoints G s x).elim }
  fac s _ := by ext _ x; exact (no_fixedPoints G s x).elim
  uniq s _ _ := by ext _ x; exact (no_fixedPoints G s x).elim

/-- The terminal diagram replaces a diagram of contractible simplicial sets. -/
private def contractibleReplacement {C : Type} [SmallCategory C] (F : C ⥤ SSet)
    (hF : ∀ c, IsWeaklyContractible (F.obj c)) (hT : IsWeaklyContractible (⊤_ SSet)) :
    InjectiveFibrantReplacement F where
  diagram := (Functor.const _).obj (⊤_ SSet)
  hom := (Functor.isTerminalConst _ terminalIsTerminal).from F
  weakEquivalence := (diagramWeakEquivalences_iff _).2 fun c ↦ (weakEquivalence_iff _).2
    (weakEquivalence_of_contractible (hF c) hT _)
  fibrant := by
    change injectiveFibrations _ _ _
    rw [(Functor.isTerminalConst C terminalIsTerminal).hom_ext
      ((Functor.isTerminalConst C terminalIsTerminal).from _) (𝟙 _)]
    exact (injectiveFibrations_iff _).2 fun _ _ _ _ _ ↦ inferInstance

example [Nontrivial G] : Nonempty (IsLimit (fixedPoints G)) ∧
    ¬ IsLimitDiagram (strictKanConeNerve (fixedPoints G) (fun _ ↦ translationNerve_kan G)
      emptyNerve_kan) := by
  refine ⟨⟨fixedPointsIsLimit G⟩, fun h ↦ ?_⟩
  have hT : IsWeaklyContractible (⊤_ SSet) := (isWeaklyContractible_iff_of_iso
    (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal)).1
      (isWeaklyContractible_stdSimplex ⦋0⦌)
  let t : Cone ((Functor.const (SingleObj G)).obj (⊤_ SSet)) := ⟨⊤_ SSet, 𝟙 _⟩
  have ht : IsLimit t :=
    { lift := fun _ ↦ terminal.from _
      fac := fun _ _ ↦ terminal.hom_ext _ _
      uniq := fun _ _ _ ↦ terminal.hom_ext _ _ }
  have hw := (isHomotopyLimit_kanQuillen_iff _ (contractibleReplacement (action G)
    (fun _ ↦ translationNerve_contractible G) hT) ht).1
      ((isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit _ _ _).1 h)
  obtain ⟨x⟩ := ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hw).2 hT).nonempty
  exact empty_elim x

/-! ### Homotopy quotients -/

/-- The free diagram on the classifying space. Its value at the object is the nerve of the slice
category, a contractible Kan complex. -/
abbrev freeDiagram : SingleObj G ⥤ SSet :=
  leftAdjointFunctor.obj (Over.mk (𝟙 (nerve (SingleObj G))))

private def freeDiagramIso (x : SingleObj G) : (freeDiagram G).obj x ≅ nerve (Over x) :=
  have h := isPullback_leftAdjointValue (Over.mk (𝟙 (nerve (SingleObj G)))) x
  have : IsIso (Over.mk (𝟙 (nerve (SingleObj G)))).hom := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (leftAdjointValueToOverNerve (Over.mk (𝟙 (nerve (SingleObj G)))) x) :=
    h.isIso_snd_of_isIso
  asIso (leftAdjointValueToOverNerve (Over.mk (𝟙 (nerve (SingleObj G)))) x)

private theorem isGroupoid_singleObj : IsGroupoid (SingleObj G) :=
  ⟨fun f ↦ (Groupoid.isoEquivHom _ _).symm f |>.isIso_hom⟩

private theorem freeDiagram_kan (x : SingleObj G) : ((freeDiagram G).obj x).KanComplex := by
  have := isGroupoid_singleObj G
  have : IsGroupoid (Over x) := ⟨fun f ↦ (Over.isoMk (asIso f.left) (Over.w f)).isIso_hom⟩
  have := kanComplex_nerve (Over x)
  have : Fibration (stdSimplex.isTerminalObj₀.from (nerve (Over x))) :=
    (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 this
  exact (isFibrant_iff_of_isTerminal ((freeDiagramIso G x).hom ≫ stdSimplex.isTerminalObj₀.from _)
    stdSimplex.isTerminalObj₀).2 inferInstance

private theorem freeDiagram_contractible (x : SingleObj G) :
    IsWeaklyContractible ((freeDiagram G).obj x) :=
  (isWeaklyContractible_iff_of_iso (freeDiagramIso G x)).2
    (isWeaklyContractible_nerve_of_isTerminal Over.mkIdTerminal)

private theorem classifyingSpace_kan : (nerve (SingleObj G)).KanComplex :=
  have := isGroupoid_singleObj G
  kanComplex_nerve _

private theorem freeDiagram_cofibrant : IsProjectivelyCofibrant (freeDiagram G) := by
  let := projectiveKanQuillenModelCategory (SingleObj G)
  exact (isProjectivelyCofibrant_iff_isCofibrant
    (projectiveKanQuillenModelCategory_cofibrations _) _).2 (isCofibrant_leftAdjointFunctor_obj _)

/-- The free diagram as a cofibrant replacement of a diagram of contractible simplicial sets. -/
private def freeReplacement {F : SingleObj G ⥤ SSet} (hF : ∀ x, IsWeaklyContractible (F.obj x))
    (f : freeDiagram G ⟶ F) : ProjectiveCofibrantReplacement F where
  diagram := freeDiagram G
  hom := f
  weakEquivalence := (diagramWeakEquivalences_iff _).2 fun x ↦ (weakEquivalence_iff _).2
    (weakEquivalence_of_contractible (freeDiagram_contractible G x) (hF x) _)
  cofibrant := freeDiagram_cofibrant G

-- The classifying space is the colimit in `spaces` of a diagram of contractible Kan complexes on
-- `SingleObj G`, that is, the homotopy quotient of a contractible space.
example : (∀ x, IsWeaklyContractible ((freeDiagram G).obj x)) ∧
    IsColimitDiagram (strictKanCoconeNerve (leftAdjointCocone (Over.mk (𝟙 (nerve (SingleObj G)))))
      (freeDiagram_kan G) (classifyingSpace_kan G)) := by
  refine ⟨freeDiagram_contractible G,
    (isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit _ _ _).2 ?_⟩
  let t := leftAdjointIsColimit (Over.mk (𝟙 (nerve (SingleObj G))))
  apply (isHomotopyColimit_kanQuillen_iff _
    (freeReplacement G (freeDiagram_contractible G) (𝟙 _)) t).2
  have h : 𝟙 _ = t.desc ((Cocone.precompose (𝟙 (freeDiagram G))).obj (leftAdjointCocone _)) :=
    t.hom_ext fun x ↦ (Category.comp_id _).trans
      ((Category.id_comp _).symm.trans (t.fac _ x).symm)
  exact h ▸ simplicialGeometricWeakEquivalences.id_mem _

/-- The classifying space of a nontrivial group is not contractible: the identity functor does
not extend to the right cone of the group. -/
private theorem classifyingSpace_not_contractible [Nontrivial G] :
    ¬ IsWeaklyContractible (nerve (SingleObj G)) := by
  intro h
  have := classifyingSpace_kan G
  have hl := (LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).1
    ((isWeaklyContractible_iff_shared _).1 h)
  let i := Join.inclLeft (SingleObj G) (Discrete PUnit)
  have : Mono (nerveMap i) :=
    LeanFormalizations.Quasicategories.nerveMap_mono_of_injective i fun _ _ e ↦ Join.left.inj e
  have : HasLiftingProperty (nerveMap i) (terminal.from (nerve (SingleObj G))) := hl _ this
  let sq : CommSq (𝟙 _) (nerveMap i) (terminal.from (nerve (SingleObj G))) (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  let E' : Cat.of (Join (SingleObj G) (Discrete PUnit)) ⟶ Cat.of (SingleObj G) :=
    nerveFunctor.fullyfaithful.preimage sq.lift
  let E := E'.toFunctor
  have hE : i ⋙ E = 𝟭 (SingleObj G) := by
    have h : i.toCatHom ≫ E' = 𝟙 (Cat.of (SingleObj G)) := by
      apply nerveFunctor.map_injective
      rw [nerveFunctor.map_comp, nerveFunctor.map_id]
      exact (congrArg (nerveMap i ≫ ·) (nerveFunctor.fullyfaithful.map_preimage
        (X := Cat.of (Join (SingleObj G) (Discrete PUnit))) (Y := Cat.of (SingleObj G))
          sq.lift)).trans sq.fac_left
    exact congrArg Cat.Hom.toFunctor h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let a : (Join.left (SingleObj.star G) : Join (SingleObj G) (Discrete PUnit)) ⟶
    Join.right ⟨⟨⟩⟩ := Join.edge _ _
  let γ : SingleObj.star G ⟶ SingleObj.star G := g
  have ha : E.map (i.map γ) ≫ E.map a = E.map a :=
    (E.map_comp _ _).symm.trans (congrArg _ rfl)
  have hγ : E.map (i.map γ) = γ := (Functor.congr_hom hE γ).trans (by
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Functor.id_map])
  rw [hγ] at ha
  let b : G := E.map a
  have hb : b * g = b := ha
  exact hg (mul_eq_left.1 hb)

/-- The constant diagram at the point. -/
abbrev pointDiagram : SingleObj G ⥤ SSet := (Functor.const _).obj Δ[0]

/-- The strict colimit cocone of the constant diagram at the point. -/
def pointCocone : Cocone (pointDiagram G) where
  pt := Δ[0]
  ι := 𝟙 _

/-- The point is the strict colimit of the constant diagram. -/
def pointCoconeIsColimit : IsColimit (pointCocone G) where
  desc s := s.ι.app (SingleObj.star G)
  fac _ _ := Category.id_comp _
  uniq _ m hm := (Category.id_comp m).symm.trans (hm (SingleObj.star G))

private theorem point_kan : (Δ[0] : SSet).KanComplex :=
  LeanFormalizations.Quasicategories.kanComplex_standardPoint

example [Nontrivial G] : Nonempty (IsColimit (pointCocone G)) ∧
    ¬ IsColimitDiagram (strictKanCoconeNerve (pointCocone G) (fun _ ↦ point_kan) point_kan) := by
  refine ⟨⟨pointCoconeIsColimit G⟩, fun h ↦ classifyingSpace_not_contractible G ?_⟩
  have hp := isWeaklyContractible_stdSimplex ⦋0⦌
  let f : freeDiagram G ⟶ pointDiagram G :=
    (Functor.isTerminalConst _ stdSimplex.isTerminalObj₀).from _
  have hw := (isHomotopyColimit_kanQuillen_iff _ (freeReplacement G (fun _ ↦ hp) f)
    (leftAdjointIsColimit _)).1
      ((isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit _ _ _).1 h)
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hw).2 hp

end

end StrictKanHomotopyLimitExamples
