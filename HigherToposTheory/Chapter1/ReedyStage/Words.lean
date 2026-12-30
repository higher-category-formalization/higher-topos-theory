module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter1.ReedyStage.Filtration
public import HigherToposTheory.Chapter1.ReedyStage.Square
public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
public import HigherToposTheory.Chapter2.SimplicialJoinPushouts
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter4.FatJoinGeneral
public import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import all HigherToposTheory.Chapter1.ReedyStage.Filtration
import all HigherToposTheory.Chapter1.ReedyStage.Square

/-!
# Word cells, their boundaries, and the successor cocone

Each word retains its ordered adjoined copies and the actual earlier-factorization category of each letter. The omitted-copy faces form the preimage of the preceding stage.
-/

@[expose] public section

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.ReedyStage
universe u
noncomputable section

theorem rightAnodyne_firstGap (P A : SSet.{u}) (hA : IsWeaklyContractible A) :
    IsRightAnodyne (simplicialJoinInr P A) := by
  let e := simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial A
  have h : e.hom ≫ simplicialJoinBifunctor.map (initial.to P ×ₘ 𝟙 A) =
      simplicialJoinInr P A := by
    simp [e, simplicialJoinInr_naturality]
  rw [← h, isRightAnodyne_iff_rightAnodyneExtensions]
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
    (MorphismProperty.of_isIso _ e.hom)
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_simplicialJoin_map_of_weaklyContractible (initial.to P) hA))

/-- In `(P ⋆ A) ⋆ Q`, omit the first factor or land in the specified suffix
subcomplex. When `P` is a point the first alternative omits the first distinguished vertex. -/
def omittedFirstOrSuffix (P A Q : SSet.{u}) (K : Q.Subcomplex) :
    (simplicialJoin (simplicialJoin P A) Q).Subcomplex :=
  SSet.Subcomplex.range (simplicialJoinBifunctor.map (simplicialJoinInr P A ×ₘ 𝟙 Q)) ⊔
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (simplicialJoin P A) ×ₘ K.ι))

theorem innerAnodyne_omittedFirstOrSuffix (P A Q : SSet.{u}) (K : Q.Subcomplex)
    (hA : IsWeaklyContractible A) :
    SSet.innerAnodyneExtensions (omittedFirstOrSuffix P A Q K).ι := by
  let j := simplicialJoinInr P A
  let : Mono j := mono_of_isRightAnodyne (rightAnodyne_firstGap P A hA)
  have po := simplicialJoin_isPushout j K.ι
    (Q := omittedFirstOrSuffix P A Q K) rfl
  exact innerAnodyneExtensions_of_isPushout_rightAnodyne_join j
    (rightAnodyne_firstGap P A hA) K.ι po.flip (SSet.Subcomplex.lift_ι _ _)
    (SSet.Subcomplex.lift_ι _ _)

/-- The string join has a distinguished point at each end and between each pair of gaps. -/
def stringJoin (gaps : List SSet.{u}) : SSet.{u} :=
  List.rec Δ[0] (fun A _ Q ↦ simplicialJoin (simplicialJoin Δ[0] A) Q) gaps

/-- The union obtained by omitting at least one of the distinguished point factors. -/
def stringMissing (gaps : List SSet.{u}) : (stringJoin gaps).Subcomplex :=
  List.rec (motive := fun gaps ↦ (stringJoin gaps).Subcomplex) ⊥
    (fun A tail K ↦ omittedFirstOrSuffix Δ[0] A (stringJoin tail) K) gaps

theorem categoricalEquivalence_stringMissing (A : SSet.{u}) (as : List SSet.{u})
    (hA : IsWeaklyContractible A) :
    SSet.categoricalEquivalences (stringMissing (A :: as)).ι := by
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
      (innerAnodyne_omittedFirstOrSuffix Δ[0] A (stringJoin as) (stringMissing as) hA))

theorem categoricalEquivalence_join_stringMissing (U V A : SSet.{u}) (as : List SSet.{u})
    (hA : IsWeaklyContractible A) :
    SSet.categoricalEquivalences
      (simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map (𝟙 U ×ₘ (stringMissing (A :: as)).ι) ×ₘ 𝟙 V)) :=
  categoricalEquivalences_simplicialJoin_map
    (categoricalEquivalences_simplicialJoin_map (SSet.categoricalEquivalences.id_mem _)
      (categoricalEquivalence_stringMissing A as hA))
    (SSet.categoricalEquivalences.id_mem _)

/-- Right-associated string join including the outgoing restricted slice. -/
def tailJoin (V : SSet.{u}) (gaps : List SSet.{u}) : SSet.{u} :=
  List.rec (simplicialJoin Δ[0] V) (fun A _ Q ↦ simplicialJoin (simplicialJoin Δ[0] A) Q) gaps

def tailMissing (V : SSet.{u}) (gaps : List SSet.{u}) : (tailJoin V gaps).Subcomplex :=
  List.rec (motive := fun gaps ↦ (tailJoin V gaps).Subcomplex)
    (SSet.Subcomplex.range (simplicialJoinInr Δ[0] V))
    (fun A tail K ↦ omittedFirstOrSuffix Δ[0] A (tailJoin V tail) K) gaps

theorem categoricalEquivalence_join_tailMissing (U V A : SSet.{u}) (as : List SSet.{u})
    (hA : IsWeaklyContractible A) :
    SSet.categoricalEquivalences
      (simplicialJoinBifunctor.map (𝟙 U ×ₘ (tailMissing V (A :: as)).ι)) := by
  apply categoricalEquivalences_simplicialJoin_map (SSet.categoricalEquivalences.id_mem _)
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
      (innerAnodyne_omittedFirstOrSuffix Δ[0] A (tailJoin V as) (tailMissing V as) hA))

private theorem augmented_id_in_range (X : SSet.{u}) (d : AugmentedSimplexCategoryᵒᵖ)
    (x : (terminalAugmentation.obj X).obj d) :
    x ∈ Set.range ((terminalAugmentation.map (𝟙 X)).app d) :=
  ⟨x, by rw [CategoryTheory.Functor.map_id]; rfl⟩

/-- In each cut the omitted-point condition is a disjunction on the two augmented blocks. -/
theorem mem_omittedFirstOrSuffix_cut (P A Q : SSet.{u}) (K : Q.Subcomplex)
    (d : SimplexCategoryᵒᵖ) (k : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1))
    (x : simplicialJoinCutTerms (simplicialJoin P A) Q d k) :
    simplicialJoinDegreeEquiv _ _ d ⟨k, x⟩ ∈ (omittedFirstOrSuffix P A Q K).obj d ↔
      let B := augmentedOrdinalCutBlocks (WithInitial.of d.unop) k
      x.1 ∈ Set.range ((terminalAugmentation.map (simplicialJoinInr P A)).app (op B.1)) ∨
        x.2 ∈ Set.range ((terminalAugmentation.map K.ι).app (op B.2)) := by
  change (_ ∈ Set.range ((simplicialJoinBifunctor.map (simplicialJoinInr P A ×ₘ 𝟙 Q)).app d) ∨
    _ ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 (simplicialJoin P A) ×ₘ K.ι)).app d)) ↔ _
  rw [simplicialJoin_map_mem_range_iff, simplicialJoin_map_mem_range_iff]
  exact or_congr (and_iff_left (augmented_id_in_range Q _ x.2))
    (and_iff_right (augmented_id_in_range (simplicialJoin P A) _ x.1))


end
end HigherToposTheory.ReedyStage

end

section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyCategory.GoodFiltration
universe u

section JoinUnder
variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]

def evalJoin {j : E} (l : C ⥤ Over j) (r : D ⥤ Under j) : Join C D ⥤ E :=
  Join.mkFunctor (l ⋙ Over.forget j) (r ⋙ Under.forget j)
    { app X := (l.obj X.1).hom ≫ (r.obj X.2).hom
      naturality X Y k := by
        change (l.map k.1).left ≫ (l.obj Y.1).hom ≫ (r.obj Y.2).hom =
          ((l.obj X.1).hom ≫ (r.obj X.2).hom) ≫ (r.map k.2).right
        rw [← Category.assoc, Over.w, Category.assoc, Under.w] }

def prependInitial {j : E} (r : D ⥤ Under j) : Join Star.{u} D ⥤ Under j :=
  Join.mkFunctor ((Functor.const Star.{u}).obj (Under.mk (𝟙 j))) r
    { app X := Under.homMk (r.obj X.2).hom (Category.id_comp _)
      naturality X Y k := by
        apply Under.UnderMorphism.ext
        change (𝟙 j) ≫ (r.obj Y.2).hom = (r.obj X.2).hom ≫ (r.map k.2).right
        rw [Category.id_comp, Under.w] }

def glueOverUnder {j : E} {f : j ⟶ j}
    (l : C ⥤ Over (Under.mk f)) (r : D ⥤ Under j) : Join C D ⥤ Under j :=
  Join.mkFunctor (l ⋙ Over.forget _) (r ⋙ Under.map f)
    { app X := (l.obj X.1).hom ≫
        Under.homMk (r.obj X.2).hom (by rfl)
      naturality X Y k := by
        change (l.map k.1).left ≫ (l.obj Y.1).hom ≫ _ =
          ((l.obj X.1).hom ≫ _) ≫ (Under.map f).map (r.map k.2)
        rw [← Category.assoc, Over.w, Category.assoc]
        congr 1
        apply Under.UnderMorphism.ext
        change (r.obj Y.2).hom = (r.obj X.2).hom ≫ (r.map k.2).right
        exact (Under.w (r.map k.2)).symm }

end JoinUnder

variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

def incomingOver : F.Incoming β ⥤ Over (F.stageStar β) where
  obj X := Over.mk (Y := (F.incomingStage β).obj X) (ObjectProperty.homMk X.obj.hom)
  map k := Over.homMk (ObjectProperty.homMk k.hom.left) (ObjectProperty.hom_ext _ (Over.w k.hom))

def outgoingUnder : F.Outgoing β ⥤ Under (F.stageStar β) where
  obj X := Under.mk (Y := (F.outgoingStage β).obj X) (ObjectProperty.homMk X.obj.hom)
  map k := Under.homMk (ObjectProperty.homMk k.hom.right) (ObjectProperty.hom_ext _ (Under.w k.hom))

abbrev stageEndo (f : F.adjoined β ⟶ F.adjoined β) : F.stageStar β ⟶ F.stageStar β :=
  ObjectProperty.homMk f

def gapFunctor (f : F.adjoined β ⟶ F.adjoined β) :
    F.EarlierFactorization β f ⥤ Over (Under.mk (F.stageEndo β f)) where
  obj T := Over.mk (Y := Under.mk (Y := ⟨T.mid, T.property.le⟩) (ObjectProperty.homMk T.leftLeg))
    (Under.homMk (ObjectProperty.homMk T.rightLeg) (ObjectProperty.hom_ext _ T.fac))
  map k := Over.homMk (Under.homMk (ObjectProperty.homMk (EarlierFactorization.midMap k))
    (ObjectProperty.hom_ext _ (EarlierFactorization.left_triangle k)))
    (Under.UnderMorphism.ext (ObjectProperty.hom_ext _ (EarlierFactorization.right_triangle k)))
  map_id _ := Over.OverMorphism.ext (Under.UnderMorphism.ext rfl)
  map_comp _ _ := Over.OverMorphism.ext (Under.UnderMorphism.ext rfl)

def firstInGap (f : F.adjoined β ⟶ F.adjoined β) :
    Star.{u} ⥤ Over (Under.mk (F.stageEndo β f)) :=
  (Functor.const Star.{u}).obj
    (Over.mk (Y := Under.mk (𝟙 (F.stageStar β)))
      (Under.homMk (F.stageEndo β f) (Category.id_comp _)))

def gapWithFirst (f : F.adjoined β ⟶ F.adjoined β) :
    Join Star.{u} (F.EarlierFactorization β f) ⥤ Over (Under.mk (F.stageEndo β f)) :=
  Join.mkFunctor (F.firstInGap β f) (F.gapFunctor β f)
    { app X := Over.homMk
        (Under.homMk (ObjectProperty.homMk X.2.leftLeg) (Category.id_comp _))
        (Under.UnderMorphism.ext (ObjectProperty.hom_ext _ X.2.fac))
      naturality X Y k := by
        apply Over.OverMorphism.ext
        apply Under.UnderMorphism.ext
        apply ObjectProperty.hom_ext
        change (𝟙 _) ≫ Y.2.leftLeg = X.2.leftLeg ≫ EarlierFactorization.midMap k.2
        rw [Category.id_comp, EarlierFactorization.left_triangle] }

def wordTail (fs : List (F.adjoined β ⟶ F.adjoined β)) : Cat.{u, u} :=
  List.rec (Cat.of (Join Star.{u} (F.Outgoing β)))
    (fun f _ D ↦ Cat.of (Join (Join Star.{u} (F.EarlierFactorization β f)) D)) fs

def wordTailFunctor (fs : List (F.adjoined β ⟶ F.adjoined β)) :
    F.wordTail β fs ⥤ Under (F.stageStar β) :=
  List.rec (motive := fun fs ↦ F.wordTail β fs ⥤ Under (F.stageStar β))
    (prependInitial (F.outgoingUnder β))
    (fun f _ tail ↦ glueOverUnder (F.gapWithFirst β f) tail) fs

def wordFunctor (fs : List (F.adjoined β ⟶ F.adjoined β)) :
    Join (F.Incoming β) (F.wordTail β fs) ⥤ F.Stage β :=
  evalJoin (F.incomingOver β) (F.wordTailFunctor β fs)

def wordNerveMap (fs : List (F.adjoined β ⟶ F.adjoined β)) :
    nerve (Join (F.Incoming β) (F.wordTail β fs)) ⟶ nerve (F.Stage β) :=
  nerveMap (F.wordFunctor β fs)

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.ReedyCategory.GoodFiltration
universe u
noncomputable section

variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

abbrev Endo := F.adjoined β ⟶ F.adjoined β

def gapNerve (f : F.Endo β) : SSet.{u} :=
  nerve (F.EarlierFactorization β f)

def wordTailIso (fs : List (F.Endo β)) :
    ReedyStage.tailJoin (F.outgoingNerve β) (fs.map (F.gapNerve β)) ≅ nerve (F.wordTail β fs) :=
  List.rec (motive := fun fs =>
      ReedyStage.tailJoin (F.outgoingNerve β) (fs.map (F.gapNerve β)) ≅ nerve (F.wordTail β fs))
    (simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.isoNerve.{u} 0).prod (Iso.refl _)) ≪≫
      (nerveJoinIso Star.{u} (F.Outgoing β)).symm)
    (fun f fs e ↦
      simplicialJoinBifunctor.mapIso
        ((simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.isoNerve.{u} 0).prod (Iso.refl _)) ≪≫
          (nerveJoinIso Star.{u} (F.EarlierFactorization β f)).symm).prod e) ≪≫
        (nerveJoinIso (Join Star.{u} (F.EarlierFactorization β f)) (F.wordTail β fs)).symm) fs

def wordCell (fs : List (F.Endo β)) :=
  simplicialJoin (F.incomingNerve β) (ReedyStage.tailJoin (F.outgoingNerve β) (fs.map (F.gapNerve β)))

def wordCellMap (fs : List (F.Endo β)) : F.wordCell β fs ⟶ nerve (F.Stage β) :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ (F.wordTailIso β fs).hom) ≫
    (nerveJoinIso (F.Incoming β) (F.wordTail β fs)).inv ≫ F.wordNerveMap β fs

def wordBoundary (fs : List (F.Endo β)) :=
  simplicialJoin (F.incomingNerve β)
    (ReedyStage.tailMissing (F.outgoingNerve β) (fs.map (F.gapNerve β))).toSSet

def wordBoundaryMap (fs : List (F.Endo β)) : F.wordBoundary β fs ⟶ F.wordCell β fs :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ (ReedyStage.tailMissing
    (F.outgoingNerve β) (fs.map (F.gapNerve β))).ι)

theorem wordBoundaryMap_mono (fs : List (F.Endo β)) : Mono (F.wordBoundaryMap β fs) :=
  simplicialJoin_map_mono _ _

theorem categoricalEquivalence_wordBoundaryMap (f : F.Endo β) (fs : List (F.Endo β))
    (hf : f ≠ 𝟙 _)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    SSet.categoricalEquivalences (F.wordBoundaryMap β (f :: fs)) :=
  ReedyStage.categoricalEquivalence_join_tailMissing _ _ _ _
    (isWeaklyContractible_earlierFactorization_of_endo_eq_id f hf hId)

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

theorem comp_ne_id_of_ne_id_left (f g : F.Endo β) (hf : f ≠ 𝟙 _)
    (hId : ∀ h : F.Endo β, R.left h ∨ R.right h → h = 𝟙 _) :
    f ≫ g ≠ 𝟙 _ := by
  intro hfg
  obtain ⟨T⟩ := isWeaklyContractible_earlierFactorization_iff.mp
    (isWeaklyContractible_earlierFactorization_of_endo_eq_id f hf hId)
  have h : T.leftLeg ≫ (T.rightLeg ≫ g) = 𝟙 (F.adjoined β) := by
    rw [← Category.assoc, T.fac, hfg]
  exact (F.no_earlier_identity_factorization β).false
    (EarlierFactorization.mk T.leftLeg (T.rightLeg ≫ g) h T.property)

theorem comp_ne_id_of_ne_id_right (f g : F.Endo β) (hg : g ≠ 𝟙 _)
    (hId : ∀ h : F.Endo β, R.left h ∨ R.right h → h = 𝟙 _) :
    f ≫ g ≠ 𝟙 _ := by
  intro hfg
  obtain ⟨T⟩ := isWeaklyContractible_earlierFactorization_iff.mp
    (isWeaklyContractible_earlierFactorization_of_endo_eq_id g hg hId)
  have h : (f ≫ T.leftLeg) ≫ T.rightLeg = 𝟙 (F.adjoined β) := by
    rw [Category.assoc, T.fac, hfg]
  exact (F.no_earlier_identity_factorization β).false
    (EarlierFactorization.mk (f ≫ T.leftLeg) T.rightLeg h T.property)

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.ReedyStage

universe u

/-- Transport the arrow between two specified vertices to their common object. -/
def vertexEndo {C : Type u} [SmallCategory C] {n : ℕ}
    (s : ComposableArrows C n) {x : C} {i j : Fin (n + 1)} (hij : i ≤ j)
    (hi : s.obj i = x) (hj : s.obj j = x) : x ⟶ x :=
  eqToHom hi.symm ≫ s.map (homOfLE hij) ≫ eqToHom hj

theorem vertexEndo_eq_id_iff {C : Type u} [SmallCategory C] {n : ℕ}
    (s : ComposableArrows C n) {x : C} {i j : Fin (n + 1)} (hij : i ≤ j)
    (hi : s.obj i = x) (hj : s.obj j = x) :
    vertexEndo s hij hi hj = 𝟙 x ↔ s.map (homOfLE hij) = eqToHom (hi.trans hj.symm) := by
  constructor
  · intro h
    calc
      _ = eqToHom hi ≫ vertexEndo s hij hi hj ≫ eqToHom hj.symm := by simp [vertexEndo]
      _ = _ := by simp [h]
  · intro h
    simp [vertexEndo, h]

private theorem map_eq_eqToHom_of_eq {C : Type u} [SmallCategory C] {n : ℕ}
    (s : ComposableArrows C n) {i j : Fin (n + 1)} (k : i ⟶ j) (e : i = j) :
    s.map k = eqToHom (congrArg s.obj e) := by
  subst j
  rw [Subsingleton.elim k (𝟙 i), s.map_id, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
theorem nerve_degenerate_of_consecutive_eqToHom {C : Type u} [SmallCategory C] {n : ℕ}
    (s : (nerve C) _⦋n + 1⦌) (i : Fin (n + 1))
    (e : s.obj i.castSucc = s.obj i.succ)
    (h : s.map (homOfLE (Fin.castSucc_le_succ i)) = eqToHom e) :
    s ∈ (nerve C).degenerate (n + 1) := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  refine ⟨i, (nerve C).δ i.castSucc s, ?_⟩
  let f := SimplexCategory.σ i ≫ SimplexCategory.δ i.castSucc
  let D := f.toOrderHom.monotone.functor
  have hD (j : Fin (n + 2)) : D.obj j = if j = i.castSucc then i.succ else j := by
    change i.castSucc.succAbove (i.predAbove j) = _
    by_cases hj : j = i.castSucc
    · subst j
      simp
    · simpa only [ite_eq_right hj] using Fin.succAbove_predAbove hj
  have hle (j : Fin (n + 2)) : j ≤ D.obj j := by
    rw [hD]
    split
    · subst j
      exact Fin.castSucc_le_succ i
    · exact le_rfl
  let η : 𝟭 _ ⟶ D :=
    { app := fun j ↦ homOfLE (hle j)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  have he (j : Fin (n + 2)) : s.obj j = (D ⋙ s).obj j := by
    change s.obj j = s.obj (D.obj j)
    rw [hD]
    split
    · subst j
      exact e
    · rfl
  have hm (j : Fin (n + 2)) : s.map (η.app j) = eqToHom (he j) := by
    by_cases hj : j = i.castSucc
    · subst j
      have hj' : D.obj i.castSucc = i.succ := by simp [hD]
      let k := homOfLE (Fin.castSucc_le_succ i) ≫ eqToHom hj'.symm
      rw [Subsingleton.elim (η.app _) k]
      dsimp only [k]
      rw [CategoryTheory.Functor.map_comp, eqToHom_map, h, eqToHom_trans]
    · exact map_eq_eqToHom_of_eq s _ (by simp [hD, hj])
  have hs : s = D ⋙ s := by
    refine CategoryTheory.Functor.ext (h_obj := he) ?_
    intro a b k
    have hh := congrArg s.map (η.naturality k)
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.id_map, hm] at hh
    rw [← cancel_mono (eqToHom (he b))]
    simp [hh]
  exact hs.symm

set_option backward.isDefEq.respectTransparency false in
theorem nerve_nondegenerate_iff_vertexEndo {C : Type u} [SmallCategory C] {n : ℕ}
    (s : (nerve C) _⦋n⦌) {x : C} (h : ∀ i, s.obj i = x) :
    s ∈ (nerve C).nonDegenerate n ↔
      ∀ i : Fin n, vertexEndo s (Fin.castSucc_le_succ i) (h i.castSucc) (h i.succ) ≠ 𝟙 x := by
  cases n with
  | zero =>
    simp only [SSet.nonDegenerate_zero, Set.mem_univ, true_iff]
    exact fun i ↦ i.elim0
  | succ n =>
    constructor
    · intro hs i hi
      exact hs (nerve_degenerate_of_consecutive_eqToHom s i _
        ((vertexEndo_eq_id_iff s _ _ _).1 hi))
    · intro hh hs
      rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hs
      obtain ⟨i, t, rfl⟩ := hs
      apply hh i
      apply (vertexEndo_eq_id_iff _ _ _ _).2
      let f := SimplexCategory.σ i
      have hij : f.toOrderHom i.castSucc = f.toOrderHom i.succ := by
        change i.predAbove i.castSucc = i.predAbove i.succ
        simp
      exact map_eq_eqToHom_of_eq t _ hij

end HigherToposTheory.ReedyStage

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

/-- A vertex lying between two adjoined vertices joined by an identity is adjoined. -/
theorem starInterval_of_vertexEndo_eq_id {n : ℕ} {σ : ComposableArrows (F.Stage β) n}
    {i j k : Fin (n + 1)} (hik : i ≤ k) (hkj : k ≤ j)
    (hi : σ.obj i = F.stageStar β) (hj : σ.obj j = F.stageStar β)
    (e : ReedyStage.vertexEndo σ (hik.trans hkj) hi hj = 𝟙 _) :
    σ.obj k = F.stageStar β := by
  by_contra hk
  let a : F.stageStar β ⟶ σ.obj k := eqToHom hi.symm ≫ σ.map (homOfLE hik)
  let b : σ.obj k ⟶ F.stageStar β := σ.map (homOfLE hkj) ≫ eqToHom hj
  have hab : a ≫ b = 𝟙 _ := by
    dsimp [a, b]
    rw [Category.assoc, ← Category.assoc (σ.map _) (σ.map _), ← CategoryTheory.Functor.map_comp]
    exact e
  exact (F.no_earlier_identity_factorization β).false (EarlierFactorization.mk a.hom b.hom
    (congrArg (fun f ↦ f.hom) hab) (F.earlier_of_ne_stageStar β _ hk))

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

namespace StarPositions

variable {F β} {n : ℕ} {σ : (nerve (F.Stage β)) _⦋n⦌} (P : F.StarPositions β σ)
  {m : ℕ} (q : ⦋P.dim⦌ ⟶ ⦋m⦌) (τ : ComposableArrows (F.Stage β) m)
  (hτ : P.trace = (nerve (F.Stage β)).map q.op τ)

include hτ in
theorem reduced_obj_star [Epi q] (i : Fin (m + 1)) : τ.obj i = F.stageStar β := by
  obtain ⟨j, rfl⟩ := SimplexCategory.epi_iff_surjective.mp (show Epi q from inferInstance) i
  have h := P.obj_trace j
  rw [hτ] at h
  exact h

/-- The ordered composites between successive adjoined blocks determine the word. -/
def wordOfTrace [Epi q] : List (F.Endo β) :=
  List.ofFn (fun i : Fin m ↦ (ReedyStage.vertexEndo τ (Fin.castSucc_le_succ i)
    (P.reduced_obj_star q τ hτ i.castSucc) (P.reduced_obj_star q τ hτ i.succ)).hom)

theorem wordOfTrace_length [Epi q] : (P.wordOfTrace q τ hτ).length = m :=
  List.length_ofFn

theorem wordOfTrace_ne_id [Epi q] (hn : τ ∈ (nerve (F.Stage β)).nonDegenerate m)
    (f : F.Endo β) (hf : f ∈ P.wordOfTrace q τ hτ) : f ≠ 𝟙 _ := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  intro he
  exact (ReedyStage.nerve_nondegenerate_iff_vertexEndo τ (P.reduced_obj_star q τ hτ)).1 hn i
    (ObjectProperty.hom_ext _ he)

theorem transported_map {i j : Fin (P.dim + 1)} (hij : i ≤ j) [Epi q] :
    ReedyStage.vertexEndo σ (P.positions.monotone hij)
        ((P.mem_range _).1 ⟨i, rfl⟩) ((P.mem_range _).1 ⟨j, rfl⟩) =
      ReedyStage.vertexEndo τ (q.toOrderHom.monotone hij)
        (P.reduced_obj_star q τ hτ (q.toOrderHom i))
        (P.reduced_obj_star q τ hτ (q.toOrderHom j)) := by
  let N := nerve (F.Stage β)
  have h (T : N _⦋P.dim⦌) (he : P.trace = T) (hT : ∀ i, T.obj i = F.stageStar β) :
      ReedyStage.vertexEndo P.trace hij (P.obj_trace i) (P.obj_trace j) =
        ReedyStage.vertexEndo T hij (hT i) (hT j) := by
    subst T
    rfl
  exact h (N.map q.op τ) hτ (fun i ↦ P.reduced_obj_star q τ hτ _)

include hτ in
/-- Any two adjoined vertices in one trace fiber bound an interval of adjoined vertices. -/
theorem sameFiber_interval [Epi q] {i j : Fin (P.dim + 1)} (hij : i ≤ j)
    (e : q.toOrderHom i = q.toOrderHom j) {k : Fin (n + 1)}
    (hik : P.positions i ≤ k) (hkj : k ≤ P.positions j) : σ.obj k = F.stageStar β := by
  apply F.starInterval_of_vertexEndo_eq_id β hik hkj
    ((P.mem_range _).1 ⟨i, rfl⟩) ((P.mem_range _).1 ⟨j, rfl⟩)
  rw [P.transported_map q τ hτ hij]
  have hid {a b : Fin (m + 1)} (hab : a ≤ b) (e' : a = b)
      (ha : τ.obj a = F.stageStar β) (hb : τ.obj b = F.stageStar β) :
      ReedyStage.vertexEndo τ hab ha hb = 𝟙 _ := by
    subst b
    unfold ReedyStage.vertexEndo
    rw [show homOfLE hab = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
    simp
  exact hid _ e _ _

end StarPositions

section Gap

variable {n : ℕ} (σ : ComposableArrows (F.Stage β) n)
  (a b : Fin (n + 1)) (hab : a ≤ b) (ha : σ.obj a = F.stageStar β) (hb : σ.obj b = F.stageStar β)

/-- A vertex in a gap provides a factorization of the composite between its endpoints. -/
def gapAt (i : Fin (n + 1)) (hai : a ≤ i) (hib : i ≤ b) (hi : σ.obj i ≠ F.stageStar β) :
    F.EarlierFactorization β (ReedyStage.vertexEndo σ hab ha hb).hom :=
  EarlierFactorization.mk (eqToHom ha.symm ≫ σ.map (homOfLE hai)).hom
    (σ.map (homOfLE hib) ≫ eqToHom hb).hom
    (congrArg (fun f : F.stageStar β ⟶ F.stageStar β ↦ f.hom) (by
      change (eqToHom ha.symm ≫ σ.map (homOfLE hai)) ≫ σ.map (homOfLE hib) ≫ eqToHom hb =
        ReedyStage.vertexEndo σ hab ha hb
      rw [Category.assoc, ← Category.assoc (σ.map _) (σ.map _), ← CategoryTheory.Functor.map_comp]
      rfl)) (F.earlier_of_ne_stageStar β _ hi)

set_option backward.isDefEq.respectTransparency false in
/-- On the interior of a gap, the arrows of the simplex give the maps in the earlier
factorization category, with both original triangles. -/
def gapChain (hgap : ∀ i, a < i → i < b → σ.obj i ≠ F.stageStar β) :
    {i : Fin (n + 1) // a < i ∧ i < b} ⥤
      F.EarlierFactorization β (ReedyStage.vertexEndo σ hab ha hb).hom where
  obj i := F.gapAt β σ a b hab ha hb i.1 i.2.1.le i.2.2.le (hgap i.1 i.2.1 i.2.2)
  map {i j} k := EarlierFactorization.homMk (σ.map (homOfLE (leOfHom k))).hom
    (congrArg (fun f : F.stageStar β ⟶ σ.obj j.1 ↦ f.hom) (by
      change (eqToHom ha.symm ≫ σ.map (homOfLE i.2.1.le)) ≫ σ.map (homOfLE (leOfHom k)) =
        eqToHom ha.symm ≫ σ.map (homOfLE j.2.1.le)
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
      rfl))
    (congrArg (fun f : σ.obj i.1 ⟶ F.stageStar β ↦ f.hom) (by
      change σ.map (homOfLE (leOfHom k)) ≫ σ.map (homOfLE j.2.2.le) ≫ eqToHom hb =
        σ.map (homOfLE i.2.2.le) ≫ eqToHom hb
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
      rfl))
  map_id i := EarlierFactorization.hom_ext (congrArg (fun f : σ.obj i.1 ⟶ σ.obj i.1 ↦ f.hom) (σ.map_id i.1))
  map_comp {i _ j} k l := EarlierFactorization.hom_ext (congrArg (fun f : σ.obj i.1 ⟶ σ.obj j.1 ↦ f.hom) (σ.map_comp
    (homOfLE (leOfHom k)) (homOfLE (leOfHom l))))

end Gap
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.ReedyStage

variable {n m : ℕ} (q : ⦋n⦌ ⟶ ⦋m⦌)

def traceFiber (v : Fin (m + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i ↦ q.toOrderHom i = v)

theorem mem_traceFiber {v : Fin (m + 1)} {i : Fin (n + 1)} :
    i ∈ traceFiber q v ↔ q.toOrderHom i = v := by
  simp [traceFiber]

theorem traceFiber_nonempty [Epi q] (v : Fin (m + 1)) : (traceFiber q v).Nonempty := by
  obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.mp (show Epi q from inferInstance) v
  exact ⟨i, (mem_traceFiber q).2 hi⟩

def firstInTraceFiber [Epi q] (v : Fin (m + 1)) : Fin (n + 1) :=
  (traceFiber q v).min' (traceFiber_nonempty q v)

def lastInTraceFiber [Epi q] (v : Fin (m + 1)) : Fin (n + 1) :=
  (traceFiber q v).max' (traceFiber_nonempty q v)

theorem firstInTraceFiber_image [Epi q] (v : Fin (m + 1)) :
    q.toOrderHom (firstInTraceFiber q v) = v :=
  (mem_traceFiber q).1 (Finset.min'_mem _ _)

theorem lastInTraceFiber_image [Epi q] (v : Fin (m + 1)) :
    q.toOrderHom (lastInTraceFiber q v) = v :=
  (mem_traceFiber q).1 (Finset.max'_mem _ _)

theorem firstInTraceFiber_le [Epi q] {v : Fin (m + 1)} {i : Fin (n + 1)}
    (h : q.toOrderHom i = v) : firstInTraceFiber q v ≤ i :=
  Finset.min'_le _ _ ((mem_traceFiber q).2 h)

theorem le_lastInTraceFiber [Epi q] {v : Fin (m + 1)} {i : Fin (n + 1)}
    (h : q.toOrderHom i = v) : i ≤ lastInTraceFiber q v :=
  Finset.le_max' _ _ ((mem_traceFiber q).2 h)

theorem lastInTraceFiber_lt_firstInTraceFiber [Epi q] {v w : Fin (m + 1)} (h : v < w) :
    lastInTraceFiber q v < firstInTraceFiber q w := by
  by_contra! hc
  have he := q.toOrderHom.monotone hc
  rw [firstInTraceFiber_image q, lastInTraceFiber_image q] at he
  exact (not_le_of_gt h) he

theorem not_between_traceFibers [Epi q] (v : Fin m) {i : Fin (n + 1)}
    (ha : lastInTraceFiber q v.castSucc < i) (hb : i < firstInTraceFiber q v.succ) : False := by
  have hl := q.toOrderHom.monotone ha.le
  have hr := q.toOrderHom.monotone hb.le
  rw [lastInTraceFiber_image q] at hl
  rw [firstInTraceFiber_image q] at hr
  rcases (eq_or_lt_of_le hl) with h | h
  · exact ha.not_ge (le_lastInTraceFiber q h.symm)
  · exact hb.not_ge (firstInTraceFiber_le q (le_antisymm hr (Fin.castSucc_lt_iff_succ_le.1 h)))

end HigherToposTheory.ReedyStage

namespace HigherToposTheory.ReedyCategory.GoodFiltration.StarPositions

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  {F : GoodFiltration R} {β : Set.Iio F.length} {n : ℕ}
  {σ : (nerve (F.Stage β)) _⦋n⦌} (P : F.StarPositions β σ)
  {m : ℕ} (q : ⦋P.dim⦌ ⟶ ⦋m⦌) [Epi q]

/-- The left endpoint of the gap following one adjoined block. -/
def gapStart (v : Fin m) : Fin (n + 1) :=
  P.positions (lastInTraceFiber q v.castSucc)

/-- The right endpoint of the gap preceding the next adjoined block. -/
def gapEnd (v : Fin m) : Fin (n + 1) :=
  P.positions (firstInTraceFiber q v.succ)

theorem gapStart_lt_gapEnd (v : Fin m) : P.gapStart q v < P.gapEnd q v :=
  P.positions.strictMono (lastInTraceFiber_lt_firstInTraceFiber q Fin.castSucc_lt_succ)

theorem gapStart_star (v : Fin m) : σ.obj (P.gapStart q v) = F.stageStar β :=
  (P.mem_range _).1 ⟨_, rfl⟩

theorem gapEnd_star (v : Fin m) : σ.obj (P.gapEnd q v) = F.stageStar β :=
  (P.mem_range _).1 ⟨_, rfl⟩

/-- Every interior vertex between successive adjoined blocks belongs to the earlier stage. -/
theorem gapInterior_ne_star (v : Fin m) {i : Fin (n + 1)}
    (hi : P.gapStart q v < i) (hj : i < P.gapEnd q v) : σ.obj i ≠ F.stageStar β := by
  intro he
  obtain ⟨i', rfl⟩ := (P.mem_range _).2 he
  exact not_between_traceFibers q v (P.positions.lt_iff_lt.1 hi) (P.positions.lt_iff_lt.1 hj)

/-- Recover the diagram of earlier factorizations in a gap between neighboring trace fibers. -/
def traceGapChain (v : Fin m) :
    {i : Fin (n + 1) // P.gapStart q v < i ∧ i < P.gapEnd q v} ⥤
      F.EarlierFactorization β (vertexEndo σ (P.gapStart_lt_gapEnd q v).le
        (P.gapStart_star q v) (P.gapEnd_star q v)).hom :=
  F.gapChain β σ _ _ _ _ _ (fun _ hi hj ↦ P.gapInterior_ne_star q v hi hj)


set_option backward.isDefEq.respectTransparency false in
/-- The composite through a gap is precisely its letter in the recovered word. -/
theorem gapEndo_eq_traceLetter (τ : ComposableArrows (F.Stage β) m)
    (hτ : P.trace = (nerve (F.Stage β)).map q.op τ) (v : Fin m) :
    (vertexEndo σ (P.gapStart_lt_gapEnd q v).le (P.gapStart_star q v) (P.gapEnd_star q v)).hom =
      (P.wordOfTrace q τ hτ).get (Fin.cast (P.wordOfTrace_length q τ hτ).symm v) := by
  have e := P.transported_map q τ hτ
    (lastInTraceFiber_lt_firstInTraceFiber q (Fin.castSucc_lt_succ (i := v))).le
  have vertex_congr {a b a' b' : Fin (m + 1)} (ha : a = a') (hb : b = b')
      (hab : a ≤ b) (hab' : a' ≤ b') :
      vertexEndo τ hab (P.reduced_obj_star q τ hτ a) (P.reduced_obj_star q τ hτ b) =
        vertexEndo τ hab' (P.reduced_obj_star q τ hτ a') (P.reduced_obj_star q τ hτ b') := by
    subst a' b'
    rfl
  have e' := e.trans (vertex_congr (lastInTraceFiber_image q v.castSucc)
    (firstInTraceFiber_image q v.succ) _ (Fin.castSucc_le_succ v))
  change _ = (List.ofFn _)[v.val]'(Fin.cast (P.wordOfTrace_length q τ hτ).symm v).isLt
  rw [List.getElem_ofFn]
  exact congrArg (fun f : F.stageStar β ⟶ F.stageStar β ↦ f.hom) e'

end HigherToposTheory.ReedyCategory.GoodFiltration.StarPositions

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.ReedyCategory.GoodFiltration.StarPositions

open ReedyStage

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  {F : GoodFiltration R} {β : Set.Iio F.length} {n m : ℕ}
  {σ : (nerve (F.Stage β)) _⦋n⦌} (P : F.StarPositions β σ)
  (q : ⦋P.dim⦌ ⟶ ⦋m⦌) [Epi q]

/-- Endpoint positions of the adjoined vertices belonging to one trace fiber. -/
def blockFirst (v : Fin (m + 1)) : Fin (n + 1) :=
  P.positions (firstInTraceFiber q v)

def blockLast (v : Fin (m + 1)) : Fin (n + 1) :=
  P.positions (lastInTraceFiber q v)

theorem blockFirst_le_last (v : Fin (m + 1)) : P.blockFirst q v ≤ P.blockLast q v :=
  P.positions.monotone (firstInTraceFiber_le q (lastInTraceFiber_image q v))

theorem beforeFirst_ne_star {i : Fin (n + 1)} (hi : i < P.blockFirst q 0) :
    σ.obj i ≠ F.stageStar β := by
  intro h
  obtain ⟨j, rfl⟩ := (P.mem_range _).2 h
  have he := q.toOrderHom.monotone (P.positions.lt_iff_lt.1 hi).le
  rw [firstInTraceFiber_image q] at he
  exact hi.not_ge (P.positions.monotone (firstInTraceFiber_le q (le_antisymm he (Fin.zero_le _))))

theorem afterLast_ne_star {i : Fin (n + 1)} (hi : P.blockLast q (Fin.last m) < i) :
    σ.obj i ≠ F.stageStar β := by
  intro h
  obtain ⟨j, rfl⟩ := (P.mem_range _).2 h
  have he := q.toOrderHom.monotone (P.positions.lt_iff_lt.1 hi).le
  rw [lastInTraceFiber_image q] at he
  exact hi.not_ge (P.positions.monotone (le_lastInTraceFiber q (le_antisymm (Fin.le_last _) he)))

variable (τ : ComposableArrows (F.Stage β) m)
  (hτ : P.trace = (nerve (F.Stage β)).map q.op τ)

include hτ in
theorem blockInterior_star (v : Fin (m + 1)) {i : Fin (n + 1)}
    (hi : P.blockFirst q v ≤ i) (hj : i ≤ P.blockLast q v) : σ.obj i = F.stageStar β :=
  P.sameFiber_interval q τ hτ (firstInTraceFiber_le q (lastInTraceFiber_image q v))
    ((firstInTraceFiber_image q v).trans (lastInTraceFiber_image q v).symm) hi hj

include hτ in
theorem blockInterior_composite (v : Fin (m + 1)) {i j : Fin (n + 1)}
    (hi : P.blockFirst q v ≤ i) (hij : i ≤ j) (hj : j ≤ P.blockLast q v)
    (hsi : σ.obj i = F.stageStar β) (hsj : σ.obj j = F.stageStar β) :
    vertexEndo σ hij hsi hsj = 𝟙 _ := by
  obtain ⟨i', rfl⟩ := (P.mem_range i).2 hsi
  obtain ⟨j', rfl⟩ := (P.mem_range j).2 hsj
  have hi' : v ≤ q.toOrderHom i' := by
    have h := q.toOrderHom.monotone (P.positions.le_iff_le.1 hi)
    rwa [firstInTraceFiber_image q] at h
  have hj' : q.toOrderHom j' ≤ v := by
    have h := q.toOrderHom.monotone (P.positions.le_iff_le.1 hj)
    rwa [lastInTraceFiber_image q] at h
  have hij' : i' ≤ j' := P.positions.le_iff_le.1 hij
  have eqv : q.toOrderHom i' = q.toOrderHom j' :=
    le_antisymm (q.toOrderHom.monotone hij') (hj'.trans hi')
  rw [P.transported_map q τ hτ hij']
  have he {a b : Fin (m + 1)} (e : a = b) (h : a ≤ b)
      (ha : τ.obj a = F.stageStar β) (hb : τ.obj b = F.stageStar β) :
      vertexEndo τ h ha hb = 𝟙 _ := by
    subst b
    unfold vertexEndo
    rw [show homOfLE h = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
    simp
  exact he eqv _ _ _

end HigherToposTheory.ReedyCategory.GoodFiltration.StarPositions

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
noncomputable section
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

abbrev WordSource (fs : List (F.Endo β)) := Join (F.Incoming β) (F.wordTail β fs)

def wordCellIso (fs : List (F.Endo β)) :
    F.wordCell β fs ≅ nerve (F.WordSource β fs) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (F.wordTailIso β fs)) ≪≫
    (nerveJoinIso (F.Incoming β) (F.wordTail β fs)).symm

theorem wordCellIso_hom_comp (fs : List (F.Endo β)) :
    (F.wordCellIso β fs).hom ≫ F.wordNerveMap β fs = F.wordCellMap β fs := rfl

/-- Each adjoined copy has its own position in a word, even when its image in the stage
is the same as that of the other copies. -/
def wordTailStar (fs : List (F.Endo β)) : Fin (fs.length + 1) → F.wordTail β fs :=
  List.rec (motive := fun fs ↦ Fin (fs.length + 1) → F.wordTail β fs)
    (fun _ ↦ Join.left (ULift.up 0))
    (fun _ _ tail ↦ Fin.cases (Join.left (Join.left (ULift.up 0)))
      (fun i ↦ Join.right (tail i))) fs

def wordStar (fs : List (F.Endo β)) (i : Fin (fs.length + 1)) : F.WordSource β fs :=
  Join.right (F.wordTailStar β fs i)

private theorem wordTailStar_image (fs : List (F.Endo β)) (i : Fin (fs.length + 1)) :
    ((F.wordTailFunctor β fs).obj (F.wordTailStar β fs i)).right = F.stageStar β := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rfl
    · exact ih i

theorem wordStar_image (fs : List (F.Endo β)) (i : Fin (fs.length + 1)) :
    (F.wordFunctor β fs).obj (F.wordStar β fs i) = F.stageStar β :=
  F.wordTailStar_image β fs i

private theorem exists_wordTailStar {fs : List (F.Endo β)} (x : F.wordTail β fs)
    (hx : ((F.wordTailFunctor β fs).obj x).right = F.stageStar β) :
    ∃ i, F.wordTailStar β fs i = x := by
  induction fs with
  | nil =>
    rcases x with x | x
    · exact ⟨0, congrArg (Join.left (D := F.Outgoing β)) (Subsingleton.elim (α := Star.{u}) _ _)⟩
    · have e : x.obj.right = F.adjoined β := congrArg ObjectProperty.FullSubcategory.obj hx
      have he := x.property
      change F.earlier β x.obj.right at he
      rw [e] at he
      simp [earlier] at he
  | cons f fs ih =>
    rcases x with (x | x) | x
    · exact ⟨0, congrArg (fun t : Star.{u} ↦ (Join.left (Join.left t) : F.wordTail β (f :: fs)))
        (Subsingleton.elim _ _)⟩
    · have e : x.mid = F.adjoined β := congrArg ObjectProperty.FullSubcategory.obj hx
      have he := x.property
      change F.earlier β x.mid at he
      rw [e] at he
      simp [earlier] at he
    · obtain ⟨i, rfl⟩ := ih x hx
      exact ⟨i.succ, rfl⟩

theorem exists_wordStar {fs : List (F.Endo β)} (x : F.WordSource β fs)
    (hx : (F.wordFunctor β fs).obj x = F.stageStar β) :
    ∃ i, F.wordStar β fs i = x := by
  rcases x with x | x
  · have e : x.obj.left = F.adjoined β := congrArg ObjectProperty.FullSubcategory.obj hx
    have he := x.property
    change F.earlier β x.obj.left at he
    rw [e] at he
    simp [earlier] at he
  · obtain ⟨i, rfl⟩ := F.exists_wordTailStar β x hx
    exact ⟨i, rfl⟩

private theorem wordTailStar_subsingleton (fs : List (F.Endo β)) (i : Fin (fs.length + 1)) :
    Subsingleton (F.wordTailStar β fs i ⟶ F.wordTailStar β fs i) := by
  induction fs with
  | nil => exact inferInstanceAs (Subsingleton (ULift (ULift.up (0 : Fin 1) ⟶ ULift.up 0)))
  | cons f fs ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact inferInstanceAs
        (Subsingleton (ULift (ULift ((ULift.up (0 : Fin 1) : Star.{u}) ⟶ ULift.up 0))))
    · let : Subsingleton (F.wordTailStar β fs i ⟶ F.wordTailStar β fs i) := ih i
      exact inferInstanceAs (Subsingleton (ULift (F.wordTailStar β fs i ⟶ F.wordTailStar β fs i)))

theorem wordStar_subsingleton (fs : List (F.Endo β)) (i : Fin (fs.length + 1)) :
    Subsingleton (F.wordStar β fs i ⟶ F.wordStar β fs i) := by
  let := F.wordTailStar_subsingleton β fs i
  exact inferInstanceAs (Subsingleton (ULift (F.wordTailStar β fs i ⟶ F.wordTailStar β fs i)))

theorem nonDegenerate_star_span_ne_id {n : ℕ} (σ : ComposableArrows (F.Stage β) n)
    (hs : σ ∈ (nerve (F.Stage β)).nonDegenerate n) (h : ∀ i, σ.obj i = F.stageStar β)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _)
    {i j : Fin (n + 1)} (hij : i < j) :
    ReedyStage.vertexEndo σ hij.le (h i) (h j) ≠ 𝟙 _ := by
  let a : Fin n := ⟨i.val, by omega⟩
  have haj : a.succ ≤ j := hij
  have hnon : ReedyStage.vertexEndo σ (Fin.castSucc_le_succ a) (h a.castSucc) (h a.succ) ≠ 𝟙 _ :=
    (ReedyStage.nerve_nondegenerate_iff_vertexEndo σ h).1 hs a
  let f := ReedyStage.vertexEndo σ (Fin.castSucc_le_succ a) (h a.castSucc) (h a.succ)
  let g := ReedyStage.vertexEndo σ haj (h a.succ) (h j)
  have he : f ≫ g = ReedyStage.vertexEndo σ hij.le (h i) (h j) := by
    dsimp only [f, g, ReedyStage.vertexEndo]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (σ.map _) (σ.map _), ← CategoryTheory.Functor.map_comp]
    rfl
  intro hid
  have hfg : f.hom ≫ g.hom = 𝟙 _ := congrArg (fun k ↦ k.hom) (he.trans hid)
  exact F.comp_ne_id_of_ne_id_left β f.hom g.hom
    (fun h ↦ hnon (ObjectProperty.hom_ext _ h)) hId hfg

/-- The distinguished copies of a nondegenerate all-adjoined face, with no repeated copy. -/
noncomputable def wordTraceEmbedding (fs : List (F.Endo β))
    {m : ℕ} (τ : ComposableArrows (F.WordSource β fs) m)
    (ha : τ ⋙ F.wordFunctor β fs ∈ (nerve (F.Stage β)).nonDegenerate m)
    (hstar : ∀ i, (τ ⋙ F.wordFunctor β fs).obj i = F.stageStar β)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    {v : Fin (m + 1) ↪ Fin (fs.length + 1) // ∀ i, F.wordStar β fs (v i) = τ.obj i} := by
  let G := F.wordFunctor β fs
  choose v hv using fun i ↦ F.exists_wordStar β (τ.obj i) (hstar i)
  have hInj : Function.Injective v := by
    suffices ∀ {i j}, i < j → v i ≠ v j by
      intro i j he
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (this hij he).elim
      · rfl
      · exact (this hji he.symm).elim
    intro i j hij he
    have e : τ.obj i = τ.obj j := (hv i).symm.trans ((congrArg (F.wordStar β fs) he).trans (hv j))
    let : Subsingleton (τ.obj i ⟶ τ.obj i) := by
      rw [← hv i]
      exact F.wordStar_subsingleton β fs (v i)
    have hm : τ.map (homOfLE hij.le) = eqToHom e := by
      have hh : τ.map (homOfLE hij.le) ≫ eqToHom e.symm = 𝟙 _ := Subsingleton.elim _ _
      rw [← cancel_mono (eqToHom e.symm)]
      simpa only [eqToHom_trans, eqToHom_refl] using hh
    apply F.nonDegenerate_star_span_ne_id β (τ ⋙ G) ha hstar hId hij
    apply (ReedyStage.vertexEndo_eq_id_iff _ _ _ _).2
    change G.map (τ.map (homOfLE hij.le)) = _
    rw [hm, eqToHom_map]
  exact ⟨⟨v, hInj⟩, hv⟩

/-- Every simplex of a word cell lands in the string stage indexed by the word's length. -/
theorem wordCellRange_le (fs : List (F.Endo β))
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    SSet.Subcomplex.range (F.wordCellMap β fs) ≤ F.stringStage β fs.length := by
  rintro d σ ⟨z, rfl⟩ m a ha hstar
  let G := F.wordFunctor β fs
  let τ := (nerve (F.WordSource β fs)).map a.op ((F.wordCellIso β fs).hom.app d z)
  have hface : (nerve (F.Stage β)).map a.op ((F.wordCellMap β fs).app d z) = τ ⋙ G := rfl
  rw [hface] at ha hstar
  let v := F.wordTraceEmbedding β fs τ ha hstar hId
  simpa using Fintype.card_le_of_injective v.1 v.1.injective

/-- Omitting a distinguished copy lowers the bound on the nondegenerate trace. -/
theorem wordImage_mem_of_missing {fs : List (F.Endo β)} {n b : ℕ}
    (τ : ComposableArrows (F.WordSource β fs) n)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _)
    (r : Fin (fs.length + 1)) (hr : ∀ i, τ.obj i ≠ F.wordStar β fs r)
    (hb : fs.length ≤ b + 1) :
    τ ⋙ F.wordFunctor β fs ∈ (F.stringStage β b).obj (op ⦋n⦌) := by
  intro m a ha hstar
  let s := (nerve (F.WordSource β fs)).map a.op τ
  let v := F.wordTraceEmbedding β fs s ha hstar hId
  have hn : ¬ Function.Surjective v.1 := by
    intro hs
    obtain ⟨i, hi⟩ := hs r
    exact hr (a.toOrderHom i) ((v.2 i).symm.trans (congrArg (F.wordStar β fs) hi))
  have hc : m + 1 < fs.length + 1 := by
    simpa using Fintype.card_lt_of_injective_not_surjective v.1 v.1.injective hn
  omega

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

private theorem wordTailStar_order (fs : List (F.Endo β))
    (i j : Fin (fs.length + 1)) (k : F.wordTailStar β fs i ⟶ F.wordTailStar β fs j) : i ≤ j := by
  induction fs with
  | nil => exact le_of_eq (@Subsingleton.elim (Fin 1) inferInstance i j)
  | cons f fs ih =>
    refine Fin.cases (fun _ ↦ Fin.zero_le _) (fun i ↦ ?_) i k
    refine Fin.cases (fun k ↦ ?_) (fun j k ↦ ?_) j
    · exact (Join.false_of_right_to_left k).elim
    · exact Fin.succ_le_succ_iff.mpr (ih i j k.down)

theorem wordStar_order (fs : List (F.Endo β))
    {i j : Fin (fs.length + 1)} (k : F.wordStar β fs i ⟶ F.wordStar β fs j) : i ≤ j :=
  F.wordTailStar_order β fs i j k.down

private theorem wordTailFirstLeg (fs : List (F.Endo β)) :
    ((F.wordTailFunctor β fs).obj (F.wordTailStar β fs 0)).hom =
      eqToHom (F.wordStar_image β fs 0).symm := by
  cases fs <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem wordTail_consecutive (fs : List (F.Endo β)) (i : Fin fs.length)
    (k : F.wordTailStar β fs i.castSucc ⟶ F.wordTailStar β fs i.succ) :
    (eqToHom (F.wordStar_image β fs i.castSucc).symm ≫
      ((F.wordTailFunctor β fs).map k).right ≫ eqToHom (F.wordStar_image β fs i.succ)).hom =
      fs.get i := by
  induction fs with
  | nil => exact i.elim0
  | cons f fs ih =>
    refine Fin.cases (fun k ↦ ?_) (fun i k ↦ ?_) i k
    · change (Join.left (Join.left (ULift.up 0)) :
        Join (Join Star.{u} (F.EarlierFactorization β f)) (F.wordTail β fs)) ⟶
          Join.right (F.wordTailStar β fs 0) at k
      have ek : k = Join.edge _ _ := Subsingleton.elim _ _
      subst k
      change (𝟙 (F.stageStar β) ≫
        (F.stageEndo β f ≫ ((F.wordTailFunctor β fs).obj (F.wordTailStar β fs 0)).hom) ≫
          eqToHom (F.wordStar_image β fs 0)).hom = f
      rw [F.wordTailFirstLeg β fs]
      simp
    · exact ih i k.down

theorem wordFunctor_consecutive (fs : List (F.Endo β)) (i : Fin fs.length)
    (k : F.wordStar β fs i.castSucc ⟶ F.wordStar β fs i.succ) :
    (eqToHom (F.wordStar_image β fs i.castSucc).symm ≫
      (F.wordFunctor β fs).map k ≫ eqToHom (F.wordStar_image β fs i.succ)).hom =
      fs.get i :=
  F.wordTail_consecutive β fs i k.down

/-- A simplex visiting each distinguished copy has a face reading the whole word. -/
theorem wordImage_not_mem_shorter {fs : List (F.Endo β)} (hfs : ∀ f ∈ fs, f ≠ 𝟙 _)
    {n : ℕ} (s : ComposableArrows (F.WordSource β fs) n)
    (h : ∀ v, ∃ i, s.obj i = F.wordStar β fs v) {b : ℕ} (hb : b < fs.length) :
    s ⋙ F.wordFunctor β fs ∉ (F.stringStage β b).obj (op ⦋n⦌) := by
  choose i hi using h
  have hmono : StrictMono i := by
    intro v w hvw
    by_contra! he
    let k := eqToHom (hi w).symm ≫ s.map (homOfLE he) ≫ eqToHom (hi v)
    exact (not_le_of_gt hvw) (F.wordStar_order β fs k)
  let a : ⦋fs.length⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨i, hmono.monotone⟩
  let X := nerve (F.Stage β)
  let t := X.map a.op (s ⋙ F.wordFunctor β fs)
  have ht (v : Fin (fs.length + 1)) : t.obj v = F.stageStar β :=
    (congrArg (F.wordFunctor β fs).obj (hi v)).trans (F.wordStar_image β fs v)
  have hn : t ∈ X.nonDegenerate fs.length := by
    apply (ReedyStage.nerve_nondegenerate_iff_vertexEndo t ht).2
    intro v hv
    let k := eqToHom (hi v.castSucc).symm ≫
      s.map (homOfLE (hmono.monotone (Fin.castSucc_le_succ v))) ≫ eqToHom (hi v.succ)
    have e := F.wordFunctor_consecutive β fs v k
    have hmap : (ReedyStage.vertexEndo t (Fin.castSucc_le_succ v)
        (ht v.castSucc) (ht v.succ)).hom = fs.get v := by
      dsimp only [k] at e
      simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans] at e
      exact e
    rw [hv] at hmap
    exact hfs _ (List.get_mem _ _) hmap.symm
  exact fun hs ↦ (not_le_of_gt hb) (hs fs.length a hn ht)

/-- Membership in the previous stage is detected by an omitted copy in the actual word cell. -/
theorem wordCellMap_mem_previous_iff {n b : ℕ} {fs : List (F.Endo β)}
    (hfs : ∀ f ∈ fs, f ≠ 𝟙 _) (hlen : fs.length = b + 1)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _)
    (z : (F.wordCell β fs) _⦋n⦌) :
    (F.wordCellMap β fs).app (op ⦋n⦌) z ∈ (F.stringStage β b).obj (op ⦋n⦌) ↔
      ∃ r, ∀ i, ((F.wordCellIso β fs).hom.app (op ⦋n⦌) z).obj i ≠ F.wordStar β fs r := by
  classical
  let s := (F.wordCellIso β fs).hom.app (op ⦋n⦌) z
  change s ⋙ F.wordFunctor β fs ∈ (F.stringStage β b).obj (op ⦋n⦌) ↔ _
  constructor
  · intro hs
    by_contra hn
    push Not at hn
    exact F.wordImage_not_mem_shorter β hfs s hn (by omega) hs
  · rintro ⟨r, hr⟩
    exact F.wordImage_mem_of_missing β s hId r hr hlen.le

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyStage

universe u

theorem image_sup {X Y : SSet.{u}} (A B : X.Subcomplex) (f : X ⟶ Y) :
    (A ⊔ B).image f = A.image f ⊔ B.image f := by
  ext d z
  change z ∈ (f.app d) '' (A.obj d ∪ B.obj d) ↔ z ∈ (f.app d) '' A.obj d ∪ (f.app d) '' B.obj d
  rw [Set.image_union]

theorem joinProperty_omitLeft {A B : Type u} [SmallCategory A] [SmallCategory B] (a : A) :
    joinProperty (fun x ↦ x ≠ a) (fun _ : B ↦ True) = (fun x ↦ x ≠ Join.left a) := by
  funext x
  rcases x with x | x
  · simp [joinProperty]
  · simp [joinProperty]

theorem joinProperty_omitRight {A B : Type u} [SmallCategory A] [SmallCategory B] (b : B) :
    joinProperty (fun _ : A ↦ True) (fun x ↦ x ≠ b) = (fun x ↦ x ≠ Join.right b) := by
  funext x
  rcases x with x | x
  · simp [joinProperty]
  · simp [joinProperty]

theorem joinProperty_omitSingletonLeft {A B : Type u} [SmallCategory A] [SmallCategory B]
    [Subsingleton A] (a : A) :
    joinProperty (fun _ : A ↦ False) (fun _ : B ↦ True) = (fun x ↦ x ≠ Join.left a) := by
  rw [← joinProperty_omitLeft]
  congr 1
  exact funext fun x ↦ propext (iff_false_intro (not_not_intro (Subsingleton.elim x a))).symm

end HigherToposTheory.ReedyStage

namespace HigherToposTheory.ReedyCategory.GoodFiltration

open ReedyStage

universe u
noncomputable section
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

private instance : Subsingleton Star.{u} :=
  ⟨fun ⟨x⟩ ⟨y⟩ ↦ congrArg ULift.up (@Subsingleton.elim (Fin 1) inferInstance x y)⟩

private theorem iSup_first_succ {L : Type*} [CompleteLattice L] {m : ℕ}
    (f : Fin (m + 1) → L) : (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin m, f i.succ := by
  apply le_antisymm
  · apply iSup_le
    refine Fin.cases le_sup_left (fun i ↦ ?_)
    exact (le_iSup (fun i : Fin m ↦ f i.succ) i).trans le_sup_right
  · exact sup_le (le_iSup f 0) (iSup_le fun i ↦ le_iSup f i.succ)

set_option backward.isDefEq.respectTransparency false in
theorem wordTailMissing_iso_range (fs : List (F.Endo β)) :
    SSet.Subcomplex.range ((tailMissing (F.outgoingNerve β) (fs.map (F.gapNerve β))).ι ≫
      (F.wordTailIso β fs).hom) =
        ⨆ r : Fin (fs.length + 1), vertexSubcomplex (fun x ↦ x ≠ F.wordTailStar β fs r) := by
  induction fs with
  | nil =>
    simp only [SSet.Subcomplex.range_comp, Subfunctor.range_ι]
    change (SSet.Subcomplex.range (simplicialJoinInr Δ[0] (F.outgoingNerve β))).image
      (F.wordTailIso β []).hom = _
    rw [← SSet.Subcomplex.range_comp]
    refine (range_joinInr_vertexSubcomplex (SSet.stdSimplex.isoNerve.{u} 0)
      (Iso.refl (F.outgoingNerve β))).trans ?_
    rw [joinProperty_omitSingletonLeft (A := Star.{u}) (ULift.up 0)]
    change _ = ⨆ r : Fin (0 + 1), vertexSubcomplex (fun x ↦ x ≠ F.wordTailStar β [] r)
    rw [iSup_first_succ]
    simp only [iSup_of_empty, sup_bot_eq]
    rfl
  | cons f fs ih =>
    let eL := simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.isoNerve.{u} 0).prod
      (Iso.refl (F.gapNerve β f))) ≪≫ (nerveJoinIso Star.{u} (F.EarlierFactorization β f)).symm
    let eR := F.wordTailIso β fs
    let M := tailMissing (F.outgoingNerve β) (fs.map (F.gapNerve β))
    let j := simplicialJoinInr Δ[0] (F.gapNerve β f)
    let e := simplicialJoinBifunctor.mapIso (eL.prod eR) ≪≫
      (nerveJoinIso (Join Star.{u} (F.EarlierFactorization β f)) (F.wordTail β fs)).symm
    simp only [SSet.Subcomplex.range_comp, Subfunctor.range_ι]
    change (SSet.Subcomplex.range (simplicialJoinBifunctor.map (j ×ₘ 𝟙 _)) ⊔
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 _ ×ₘ M.ι))).image e.hom = _
    rw [image_sup, ← SSet.Subcomplex.range_comp, ← SSet.Subcomplex.range_comp]
    have hj : SSet.Subcomplex.range (j ≫ eL.hom) =
        vertexSubcomplex (fun x ↦ x ≠ Join.left (ULift.up 0)) := by
      refine (range_joinInr_vertexSubcomplex (SSet.stdSimplex.isoNerve.{u} 0)
        (Iso.refl (nerve (F.EarlierFactorization β f)))).trans ?_
      rw [joinProperty_omitSingletonLeft (A := Star.{u}) (ULift.up 0)]
    have hL := range_joinMap_vertexSubcomplex eL eR j (𝟙 _) _ _ hj
      (range_iso_is_vertexSubcomplex eR)
    have hR := range_joinMap_vertexSubcomplex_iSup_right eL eR (𝟙 _) M.ι _ _
      (range_iso_is_vertexSubcomplex eL) ih
    change SSet.Subcomplex.range (_ ≫ (simplicialJoinBifunctor.mapIso (eL.prod eR)).hom ≫ _) ⊔
      SSet.Subcomplex.range (_ ≫ (simplicialJoinBifunctor.mapIso (eL.prod eR)).hom ≫ _) = _
    refine (congrArg₂ (· ⊔ ·) hL hR).trans ?_
    simp only [joinProperty_omitLeft, joinProperty_omitRight]
    change _ = ⨆ r : Fin (fs.length + 1 + 1), vertexSubcomplex
      (fun x : Join (Join Star.{u} (F.EarlierFactorization β f)) (F.wordTail β fs) ↦
        x ≠ F.wordTailStar β (f :: fs) r)
    exact (iSup_first_succ (fun r : Fin (fs.length + 1 + 1) ↦
      vertexSubcomplex (fun x ↦ x ≠ F.wordTailStar β (f :: fs) r))).symm

set_option backward.isDefEq.respectTransparency false in
theorem wordBoundary_iso_range (fs : List (F.Endo β)) :
    SSet.Subcomplex.range (F.wordBoundaryMap β fs ≫ (F.wordCellIso β fs).hom) =
      ⨆ r : Fin (fs.length + 1), vertexSubcomplex (fun x ↦ x ≠ F.wordStar β fs r) := by
  change SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 _ ×ₘ _) ≫
    (simplicialJoinBifunctor.mapIso ((Iso.refl (F.incomingNerve β)).prod (F.wordTailIso β fs))).hom ≫
      (nerveJoinIso _ _).inv) = _
  rw [range_joinMap_vertexSubcomplex_iSup_right (Iso.refl (F.incomingNerve β))
    (F.wordTailIso β fs) _ _ _ _ (range_iso_is_vertexSubcomplex _)
    (F.wordTailMissing_iso_range β fs)]
  congr 1
  funext r
  rw [joinProperty_omitRight]
  rfl

/-- The actual special-face inclusion is precisely the inverse image of the previous stage. -/
theorem wordBoundary_preimage {fs : List (F.Endo β)} {b : ℕ}
    (hfs : ∀ f ∈ fs, f ≠ 𝟙 _) (hlen : fs.length = b + 1)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    (F.stringStage β b).preimage (F.wordCellMap β fs) =
      SSet.Subcomplex.range (F.wordBoundaryMap β fs) := by
  ext ⟨⟨n⟩⟩ z
  let d := op ⦋n⦌
  let e := F.wordCellIso β fs
  change (F.wordCellMap β fs).app d z ∈ (F.stringStage β b).obj d ↔
    z ∈ Set.range ((F.wordBoundaryMap β fs).app d)
  rw [F.wordCellMap_mem_previous_iff β hfs hlen hId]
  have hh : e.hom.app d z ∈ (SSet.Subcomplex.range (F.wordBoundaryMap β fs ≫ e.hom)).obj d ↔
      z ∈ Set.range ((F.wordBoundaryMap β fs).app d) := by
    change (∃ x, e.hom.app d ((F.wordBoundaryMap β fs).app d x) = e.hom.app d z) ↔ _
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (mono_iff_injective (e.hom.app d)).1 inferInstance hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  rw [← hh, F.wordBoundary_iso_range β fs, Subfunctor.iSup_obj, Set.mem_iUnion]
  rfl

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

private theorem wordTailStar_hom_subsingleton (fs : List (F.Endo β))
    (i j : Fin (fs.length + 1)) :
    Subsingleton (F.wordTailStar β fs i ⟶ F.wordTailStar β fs j) := by
  induction fs with
  | nil => exact inferInstanceAs (Subsingleton (ULift ((ULift.up 0 : Star.{u}) ⟶ ULift.up 0)))
  | cons f fs ih =>
    refine Fin.cases (fun j ↦ ?_) (fun i j ↦ ?_) i j
    · refine Fin.cases ?_ (fun _ ↦ ?_) j
      · exact inferInstanceAs (Subsingleton (ULift (ULift ((ULift.up 0 : Star.{u}) ⟶ ULift.up 0))))
      · exact inferInstanceAs (Subsingleton PUnit)
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact inferInstanceAs (Subsingleton PEmpty)
      · let := ih i j
        exact inferInstanceAs (Subsingleton (ULift (F.wordTailStar β fs i ⟶ F.wordTailStar β fs j)))

theorem wordStar_hom_subsingleton (fs : List (F.Endo β)) (i j : Fin (fs.length + 1)) :
    Subsingleton (F.wordStar β fs i ⟶ F.wordStar β fs j) := by
  let := F.wordTailStar_hom_subsingleton β fs i j
  exact inferInstanceAs (Subsingleton (ULift (F.wordTailStar β fs i ⟶ F.wordTailStar β fs j)))

def wordTailStar_hom (fs : List (F.Endo β)) {i j : Fin (fs.length + 1)} (h : i ≤ j) :
    F.wordTailStar β fs i ⟶ F.wordTailStar β fs j := by
  induction fs with
  | nil => exact ULift.up (𝟙 _)
  | cons f fs ih =>
    refine Fin.cases (fun j _ ↦ ?_) (fun i j h ↦ ?_) i j h
    · refine Fin.cases ?_ (fun _ ↦ ?_) j
      · exact 𝟙 _
      · exact Join.edge _ _
    · refine Fin.cases (fun h ↦ ?_) (fun j h ↦ ?_) j h
      · change i.val + 1 ≤ 0 at h
        omega
      · exact (Join.inclRight _ _).map (ih (Fin.succ_le_succ_iff.1 h))

/-- The ordered spine of distinguished copies in a word cell. -/
def wordStarChain (fs : List (F.Endo β)) : ComposableArrows (F.WordSource β fs) fs.length where
  obj := F.wordStar β fs
  map k := (Join.inclRight _ _).map (F.wordTailStar_hom β fs (leOfHom k))
  map_id _ := (F.wordStar_hom_subsingleton β fs _ _).elim _ _
  map_comp _ _ := (F.wordStar_hom_subsingleton β fs _ _).elim _ _

/-- The spine, mapped into the stage, is nondegenerate when its letters are nonidentity. -/
theorem wordStarChain_nondegenerate (fs : List (F.Endo β)) (hfs : ∀ f ∈ fs, f ≠ 𝟙 _) :
    F.wordStarChain β fs ⋙ F.wordFunctor β fs ∈ (nerve (F.Stage β)).nonDegenerate fs.length := by
  apply (ReedyStage.nerve_nondegenerate_iff_vertexEndo _ (F.wordStar_image β fs)).2
  intro i hi
  have h := F.wordFunctor_consecutive β fs i
    ((F.wordStarChain β fs).map (homOfLE (Fin.castSucc_le_succ i)))
  change (ReedyStage.vertexEndo (F.wordStarChain β fs ⋙ F.wordFunctor β fs)
    (Fin.castSucc_le_succ i) (F.wordStar_image β fs i.castSucc)
    (F.wordStar_image β fs i.succ)).hom = fs.get i at h
  rw [hi] at h
  exact hfs _ (List.get_mem _ _) h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The trace of a simplex visiting every distinguished copy is a degeneracy of the word spine.
The surjection records the distinguished copy used at each adjoined vertex. -/
theorem wordStarChain_trace_positions {fs : List (F.Endo β)} {n : ℕ} (s : ComposableArrows (F.WordSource β fs) n)
    (h : ∀ v, ∃ i, s.obj i = F.wordStar β fs v)
    (P : F.StarPositions β (s ⋙ F.wordFunctor β fs)) :
    ∃ q : ⦋P.dim⦌ ⟶ ⦋fs.length⦌, Epi q ∧
      P.trace = (nerve (F.Stage β)).map q.op (F.wordStarChain β fs ⋙ F.wordFunctor β fs) ∧
      ∀ i, F.wordStar β fs (q.toOrderHom i) = s.obj (P.positions i) := by
  let G := F.wordFunctor β fs
  let t := (nerve (F.WordSource β fs)).map P.simplexMap.op s
  choose w hw using fun i ↦ F.exists_wordStar β (t.obj i) (P.obj_trace i)
  have hmono : Monotone w := by
    intro i j hij
    exact F.wordStar_order β fs
      (eqToHom (hw i) ≫ t.map (homOfLE hij) ≫ eqToHom (hw j).symm)
  let q : ⦋P.dim⦌ ⟶ ⦋fs.length⦌ := SimplexCategory.mkHom ⟨w, hmono⟩
  refine ⟨q, SimplexCategory.epi_iff_surjective.mpr ?_, ?_, hw⟩
  · intro v
    obtain ⟨i, hi⟩ := h v
    have he : (s ⋙ G).obj i = F.stageStar β :=
      (congrArg G.obj hi).trans (F.wordStar_image β fs v)
    obtain ⟨j, rfl⟩ := (P.mem_range i).2 he
    have ej : F.wordStar β fs (w j) = F.wordStar β fs v := (hw j).trans hi
    exact ⟨j, le_antisymm (F.wordStar_order β fs (eqToHom ej))
      (F.wordStar_order β fs (eqToHom ej.symm))⟩
  · let u := (nerve (F.WordSource β fs)).map q.op (F.wordStarChain β fs)
    have hu : u = t := by
      refine CategoryTheory.Functor.ext (h_obj := hw) ?_
      intro i j k
      let : Subsingleton (t.obj i ⟶ t.obj j) := by
        rw [← hw i, ← hw j]
        exact F.wordStar_hom_subsingleton β fs _ _
      let : Subsingleton (u.obj i ⟶ u.obj j) := F.wordStar_hom_subsingleton β fs _ _
      exact Subsingleton.elim _ _
    change t ⋙ G = u ⋙ G
    rw [hu]

theorem wordStarChain_trace {fs : List (F.Endo β)} {n : ℕ}
    (s : ComposableArrows (F.WordSource β fs) n)
    (h : ∀ v, ∃ i, s.obj i = F.wordStar β fs v)
    (P : F.StarPositions β (s ⋙ F.wordFunctor β fs)) :
    ∃ q : ⦋P.dim⦌ ⟶ ⦋fs.length⦌, Epi q ∧
      P.trace = (nerve (F.Stage β)).map q.op (F.wordStarChain β fs ⋙ F.wordFunctor β fs) := by
  obtain ⟨q, hq, e, _⟩ := F.wordStarChain_trace_positions β s h P
  exact ⟨q, hq, e⟩

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

/-- Read the consecutive endomorphisms of an all-adjoined chain. -/
def readStarWord {m : ℕ} (τ : ComposableArrows (F.Stage β) m)
    (hτ : ∀ i, τ.obj i = F.stageStar β) : List (F.Endo β) :=
  List.ofFn fun i : Fin m ↦ (ReedyStage.vertexEndo τ (Fin.castSucc_le_succ i)
    (hτ i.castSucc) (hτ i.succ)).hom

set_option backward.isDefEq.respectTransparency false in
theorem readStarWord_wordStarChain (fs : List (F.Endo β)) :
    F.readStarWord β (F.wordStarChain β fs ⋙ F.wordFunctor β fs) (F.wordStar_image β fs) = fs := by
  apply List.ext_getElem
  · exact List.length_ofFn
  · intro i hi1 hi2
    unfold readStarWord
    rw [List.getElem_ofFn]
    exact F.wordFunctor_consecutive β fs ⟨i, hi2⟩
      ((F.wordStarChain β fs).map (homOfLE (Fin.castSucc_le_succ ⟨i, hi2⟩)))

private theorem readStarWord_unique {n m₁ m₂ : ℕ}
    (z : (nerve (F.Stage β)) _⦋n⦌)
    (f₁ : ⦋n⦌ ⟶ ⦋m₁⦌) [Epi f₁] (y₁ : (nerve (F.Stage β)).nonDegenerate m₁)
    (h₁ : z = (nerve (F.Stage β)).map f₁.op y₁.1) (hy₁ : ∀ i, y₁.1.obj i = F.stageStar β)
    (f₂ : ⦋n⦌ ⟶ ⦋m₂⦌) [Epi f₂] (y₂ : (nerve (F.Stage β)).nonDegenerate m₂)
    (h₂ : z = (nerve (F.Stage β)).map f₂.op y₂.1) (hy₂ : ∀ i, y₂.1.obj i = F.stageStar β) :
    F.readStarWord β y₁.1 hy₁ = F.readStarWord β y₂.1 hy₂ := by
  have he := (nerve (F.Stage β)).unique_nonDegenerate_dim z f₁ y₁ h₁ f₂ y₂ h₂
  subst m₂
  have he := (nerve (F.Stage β)).unique_nonDegenerate_simplex z f₁ y₁ h₁ f₂ y₂ h₂
  subst y₂
  rfl

private theorem trace_of_word_image {n : ℕ} {σ : ComposableArrows (F.Stage β) n}
    (P : F.StarPositions β σ) {fs : List (F.Endo β)} (s : ComposableArrows (F.WordSource β fs) n)
    (e : σ = s ⋙ F.wordFunctor β fs)
    (hs : ∀ v, ∃ i, s.obj i = F.wordStar β fs v) :
    ∃ q : ⦋P.dim⦌ ⟶ ⦋fs.length⦌, Epi q ∧
      P.trace = (nerve (F.Stage β)).map q.op (F.wordStarChain β fs ⋙ F.wordFunctor β fs) := by
  subst σ
  exact F.wordStarChain_trace β s hs P

/-- A simplex outside the omitted-copy faces determines its word in the successor coproduct. -/
theorem word_eq_of_same_image {n : ℕ} {fs gs : List (F.Endo β)}
    (hfs : ∀ f ∈ fs, f ≠ 𝟙 _) (hgs : ∀ g ∈ gs, g ≠ 𝟙 _)
    (s : ComposableArrows (F.WordSource β fs) n) (t : ComposableArrows (F.WordSource β gs) n)
    (hs : ∀ v, ∃ i, s.obj i = F.wordStar β fs v)
    (ht : ∀ v, ∃ i, t.obj i = F.wordStar β gs v)
    (e : s ⋙ F.wordFunctor β fs = t ⋙ F.wordFunctor β gs) : fs = gs := by
  obtain ⟨i, hi⟩ := hs 0
  let σ := s ⋙ F.wordFunctor β fs
  let P := F.starPositions β σ
    ⟨i, (congrArg (F.wordFunctor β fs).obj hi).trans (F.wordStar_image β fs 0)⟩
  obtain ⟨q₁, hq₁, he₁⟩ := F.trace_of_word_image β P s rfl hs
  obtain ⟨q₂, hq₂, he₂⟩ := F.trace_of_word_image β P t e ht
  let y₁ : (nerve (F.Stage β)).nonDegenerate fs.length :=
    ⟨_, F.wordStarChain_nondegenerate β fs hfs⟩
  let y₂ : (nerve (F.Stage β)).nonDegenerate gs.length :=
    ⟨_, F.wordStarChain_nondegenerate β gs hgs⟩
  have h := F.readStarWord_unique β P.trace q₁ y₁ he₁ (F.wordStar_image β fs)
    q₂ y₂ he₂ (F.wordStar_image β gs)
  exact (F.readStarWord_wordStarChain β fs).symm.trans (h.trans (F.readStarWord_wordStarChain β gs))

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
noncomputable section
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

/-- The cells attached in passing from string stage n to string stage n+1. -/
abbrev SuccessorWords (n : ℕ) :=
  {fs : List (F.Endo β) // fs.length = n + 1 ∧ ∀ f ∈ fs, f ≠ 𝟙 _}

theorem wordBoundaryRange_le_previous {n : ℕ} (fs : F.SuccessorWords β n)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    SSet.Subcomplex.range (F.wordBoundaryMap β fs.1 ≫ F.wordCellMap β fs.1) ≤
      F.stringStage β n := by
  rintro d _ ⟨z, rfl⟩
  have h : (F.wordBoundaryMap β fs.1).app d z ∈
      (SSet.Subcomplex.range (F.wordBoundaryMap β fs.1)).obj d := ⟨z, rfl⟩
  rw [← F.wordBoundary_preimage β fs.2.2 fs.2.1 hId] at h
  exact h

def successorBoundaryLeg {n : ℕ} (fs : F.SuccessorWords β n)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    F.wordBoundary β fs.1 ⟶ (F.stringStage β n).toSSet :=
  (F.stringStage β n).lift _ (F.wordBoundaryRange_le_previous β fs hId)

def successorCellLeg {n : ℕ} (fs : F.SuccessorWords β n)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    F.wordCell β fs.1 ⟶ (F.stringStage β (n + 1)).toSSet :=
  (F.stringStage β (n + 1)).lift _ (fs.2.1 ▸ F.wordCellRange_le β fs.1 hId)

def successorInclusion (n : ℕ) :
    (F.stringStage β n).toSSet ⟶ (F.stringStage β (n + 1)).toSSet :=
  SSet.Subcomplex.homOfLE (F.stringStage_mono β (Nat.le_succ n))

theorem successorCellCommSq {n : ℕ} (fs : F.SuccessorWords β n)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    CommSq (F.wordBoundaryMap β fs.1) (F.successorBoundaryLeg β fs hId)
      (F.successorCellLeg β fs hId) (F.successorInclusion β n) := by
  constructor
  apply (cancel_mono (F.stringStage β (n + 1)).ι).1
  simp [successorBoundaryLeg, successorCellLeg, successorInclusion]

/-- The actual cocone of the successor attachment, before proving its pushout property. -/
theorem successorSquare (n : ℕ)
    (hId : ∀ g : F.Endo β, R.left g ∨ R.right g → g = 𝟙 _) :
    CommSq (Limits.Sigma.map (fun fs : F.SuccessorWords β n ↦ F.wordBoundaryMap β fs.1))
      (Limits.Sigma.desc (fun fs : F.SuccessorWords β n ↦ F.successorBoundaryLeg β fs hId))
      (Limits.Sigma.desc (fun fs : F.SuccessorWords β n ↦ F.successorCellLeg β fs hId))
      (F.successorInclusion β n) := by
  constructor
  apply Limits.Sigma.hom_ext
  intro fs
  simpa only [Category.assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc_assoc,
    Limits.Sigma.ι_comp_desc] using (F.successorCellCommSq β fs hId).w

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end
