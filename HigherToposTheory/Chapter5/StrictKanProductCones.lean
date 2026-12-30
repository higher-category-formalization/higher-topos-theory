module

public import HigherToposTheory.Chapter4.StrictKanLimitCones
public import HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

/-!
# Products of Kan complexes as limits in spaces

Let `F` be a strict diagram of Kan complexes on a small category `C`, and let `t` be a cone in `C`
on a discrete diagram `G`. The induced cone in `spaces` is a limit cone exactly when the map from
`F(t.pt)` to the product of the values `F(G a)` is a weak homotopy equivalence
(`isLimitDiagram_strictKanCone_discrete_iff`). The index set is arbitrary.

By `isLimitDiagram_strictKanCone_iff` the limit condition concerns sections of the relative nerve
of `F`. A cone on `H ⋙ F` with apex `K` gives sections over the nerve of `H`, parametrized by `K`
(`coneSection`). Over a point this is the identification of the fibre of the relative nerve, over
a discrete category it is the product of these identifications, and over a category with an initial
object the sections are given by the value at the initial object.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve

universe u

namespace HigherToposTheory

noncomputable section

namespace StrictKanProductCones

variable {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {F : C ⥤ SSet.{u}}

/-- The simplex of the relative nerve given by a chain in `D` and a simplex of the apex of a cone
on `H ⋙ F`. -/
private def coneSimplex (H : D ⥤ C) (s : Cone (H ⋙ F)) (d : SimplexCategory)
    (σ : ComposableArrows D d.len) (x : s.pt.obj (op d)) : Simplex F d.len where
  base := σ ⋙ H
  value j := SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
    SSet.yonedaEquiv.symm x ≫ s.π.app (σ.obj j)
  compatible {i j} h := by
    change _ ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ (H ⋙ F).map (σ.map (homOfLE h))
    rw [Category.assoc, Category.assoc, s.w, ← Category.assoc (SSet.stdSimplex.map _),
      ← Functor.map_comp, prefixInclusion_comp]

private theorem coneSimplex_restrict (H : D ⥤ C) (s : Cone (H ⋙ F)) {d e : SimplexCategory}
    (a : e ⟶ d) (σ : ComposableArrows D d.len) (x : s.pt.obj (op d)) :
    coneSimplex H s e ((nerve D).map a.op σ) (s.pt.map a.op x) =
      (coneSimplex H s d σ x).restrict a := by
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm (s.pt.map a.op x) ≫ s.π.app (σ.obj (a.toOrderHom j)) =
    SSet.stdSimplex.map (prefixRestriction a j) ≫
      SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ (a.toOrderHom j).isLt)) ≫
        SSet.yonedaEquiv.symm x ≫ s.π.app (σ.obj (a.toOrderHom j))
  have h : SSet.yonedaEquiv.symm (s.pt.map a.op x) =
      SSet.stdSimplex.map a ≫ SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rw [h, Category.assoc, ← Category.assoc, ← Category.assoc (SSet.stdSimplex.map _),
    ← Functor.map_comp, ← Functor.map_comp, prefixRestriction_comp_inclusion]

/-- The family of sections given by a cone. -/
private def coneFamily (H : D ⥤ C) (s : Cone (H ⋙ F)) : nerve D ⊗ s.pt ⟶ relativeNerve F where
  app d := ↾fun p ↦ coneSimplex H s d.unop p.1 p.2
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨σ, x⟩
    exact coneSimplex_restrict H s a.unop σ x

/-- A cone on `H ⋙ F` gives a family of sections of the relative nerve of `F` over the nerve
of `H`. -/
private def coneSection (H : D ⥤ C) (s : Cone (H ⋙ F)) :
    s.pt ⟶ sectionSpace (relativeNerveProjection F) (nerveMap H) :=
  (sectionSpaceHomEquiv _ _ _).symm ⟨coneFamily H s, rfl⟩

private theorem coneSection_val (H : D ⥤ C) (s : Cone (H ⋙ F)) :
    (sectionSpaceHomEquiv _ _ _ (coneSection H s)).val = coneFamily H s :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem coneSection_restrict (H : D ⥤ C) (s : Cone (H ⋙ F)) (Q : E ⥤ D) :
    coneSection H s ≫ sectionSpaceRestrictTo (relativeNerveProjection F) (nerveMap Q)
        (show nerveMap Q ≫ nerveMap H = nerveMap (Q ⋙ H) from rfl) =
      coneSection (Q ⋙ H) (s.whisker Q) := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceHomEquiv_restrictTo, coneSection_val]
  exact (coneSection_val (Q ⋙ H) (s.whisker Q)).symm

/-- A morphism of cones intertwines the families of sections. -/
private theorem hom_comp_coneSection (H : D ⥤ C) {s s' : Cone (H ⋙ F)} (m : s' ⟶ s) :
    m.hom ≫ coneSection H s = coneSection H s' := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceHomEquiv_comp_parameter, coneSection_val, coneSection_val]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨σ, x⟩
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change _ ≫ SSet.yonedaEquiv.symm (m.hom.app d x) ≫ s.π.app (σ.obj j) =
    _ ≫ SSet.yonedaEquiv.symm x ≫ s'.π.app (σ.obj j)
  rw [← m.w (σ.obj j), ← Category.assoc (SSet.yonedaEquiv.symm x)]
  congr 2
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

section Point

variable (H : Discrete PUnit.{u + 1} ⥤ C) (s : Cone (H ⋙ F))

private abbrev star : Discrete PUnit.{u + 1} := ⟨PUnit.unit⟩

/-- The inclusion of a parameter object in its product with the nerve of a point. -/
private def pointInclusion (T : SSet.{u}) : T ⟶ nerve (Discrete PUnit.{u + 1}) ⊗ T :=
  lift (SSet.const (nerveEquiv.symm star)) (𝟙 T)

private theorem pointInclusion_app (T : SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (p : (nerve (Discrete PUnit.{u + 1}) ⊗ T).obj d) :
    (pointInclusion T).app d p.2 = p := by
  refine Prod.ext ?_ rfl
  exact CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
    fun _ _ _ ↦ Subsingleton.elim _ _

private theorem pointInclusion_family {T : SSet.{u}} (k : T ⟶ s.pt) :
    pointInclusion T ≫ nerve (Discrete PUnit.{u + 1}) ◁ k ≫ coneFamily H s =
      (k ≫ s.π.app star) ≫ relativeNerveFiberInclusion F (H.obj star) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  have hb : ((Functor.const _).obj star :
        ComposableArrows (Discrete PUnit.{u + 1}) d.unop.len) ⋙ H =
      (Functor.const _).obj (H.obj star) :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
      change H.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      rw [H.map_id, Category.comp_id, Category.comp_id]
  refine Simplex.ext_value hb fun j ↦ heq_of_eq ?_
  change _ ≫ SSet.yonedaEquiv.symm (k.app d x) ≫ s.π.app star =
    _ ≫ SSet.yonedaEquiv.symm ((k ≫ s.π.app star).app d x)
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private theorem isIso_coneSection_point [IsIso (s.π.app star)] : IsIso (coneSection H s) := by
  have hpb := isPullback_relativeNerveFiber F (H.obj star)
  apply isIso_of_yoneda_map_bijective
  intro T
  constructor
  · intro k k' h
    have h' := congrArg (fun t ↦ pointInclusion T ≫ (sectionSpaceHomEquiv _ _ _ t).val) h
    simp only [sectionSpaceHomEquiv_comp_parameter, coneSection_val,
      pointInclusion_family] at h'
    exact (cancel_mono (s.π.app star)).1
      (hpb.hom_ext h' (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  · intro h
    let f := sectionSpaceHomEquiv _ _ _ h
    have hf : (pointInclusion T ≫ f.val) ≫ relativeNerveProjection F =
        SSet.stdSimplex.isTerminalObj₀.from T ≫ SSet.const (nerveEquiv.symm (H.obj star)) := by
      rw [Category.assoc, f.property, ← Category.assoc, pointInclusion, lift_fst]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
      change H.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      rw [H.map_id, Category.comp_id, Category.comp_id]
    refine ⟨hpb.lift _ _ hf ≫ inv (s.π.app star), ?_⟩
    apply sectionSpace_hom_ext
    change (sectionSpaceHomEquiv _ _ _ (_ ≫ coneSection H s)).val = _
    rw [sectionSpaceHomEquiv_comp_parameter, coneSection_val]
    have h' := (pointInclusion_family H s (hpb.lift _ _ hf ≫ inv (s.π.app star))).trans
      ((congrArg (· ≫ relativeNerveFiberInclusion F (H.obj star)) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))).trans
          (hpb.lift_fst _ _ _))
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro p
    have hp := congr(($h').app d p.2)
    rwa [NatTrans.comp_app, NatTrans.comp_app, comp_apply, comp_apply,
      pointInclusion_app T p] at hp

end Point

section Discrete

variable {A : Type u} (G : Discrete A ⥤ C)

/-- The inclusion of one index. -/
private abbrev indexPoint (a : A) : Discrete PUnit.{u + 1} ⥤ Discrete A :=
  (Functor.const _).obj ⟨a⟩

private theorem sections_ext {T : SSet.{u}}
    {h h' : T ⟶ sectionSpace (relativeNerveProjection F) (nerveMap G)}
    (H : ∀ a, h ≫ sectionSpaceRestrictTo (relativeNerveProjection F) (nerveMap (indexPoint a))
        (show nerveMap (indexPoint a) ≫ nerveMap G = nerveMap (indexPoint a ⋙ G) from rfl) =
      h' ≫ sectionSpaceRestrictTo (relativeNerveProjection F) (nerveMap (indexPoint a))
        (show nerveMap (indexPoint a) ≫ nerveMap G = nerveMap (indexPoint a ⋙ G) from rfl)) :
    h = h' := by
  apply sectionSpace_hom_ext
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨σ, x⟩
  let σ' : ComposableArrows (Discrete A) d.unop.len := σ
  let a := (σ'.obj 0).as
  have hσ : σ' = ((Functor.const _).obj star : ComposableArrows (Discrete PUnit.{u + 1}) _) ⋙
      indexPoint a :=
    CategoryTheory.Functor.ext
      (fun i ↦ Discrete.ext (Discrete.eq_of_hom (σ'.map (homOfLE (Fin.zero_le i)))).symm)
      fun _ _ _ ↦ Subsingleton.elim _ _
  have ha := congrArg (fun t ↦ (sectionSpaceHomEquiv _ _ _ t).val) (H a)
  simp only [sectionSpaceHomEquiv_restrictTo] at ha
  have hx := congr(($ha).app d
    (((Functor.const _).obj star : ComposableArrows (Discrete PUnit.{u + 1}) d.unop.len), x))
  have e : ((σ, x) : (nerve (Discrete A) ⊗ T).obj d) =
      (nerveMap (indexPoint a) ▷ T).app d
        (((Functor.const _).obj star : ComposableArrows (Discrete PUnit.{u + 1}) d.unop.len), x) :=
    Prod.ext hσ rfl
  rw [e]
  exact hx

/-- The point cone at one index. -/
private abbrev pointCone (a : A) : Cone ((indexPoint a ⋙ G) ⋙ F) where
  pt := F.obj (G.obj ⟨a⟩)
  π := { app _ := 𝟙 _
         naturality _ _ _ := by
           change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ F.map (G.map (𝟙 _))
           rw [G.map_id, F.map_id] }

private theorem coneSection_restrict_index (s : Cone (G ⋙ F)) (a : A) :
    coneSection G s ≫ sectionSpaceRestrictTo (relativeNerveProjection F) (nerveMap (indexPoint a))
        (show nerveMap (indexPoint a) ≫ nerveMap G = nerveMap (indexPoint a ⋙ G) from rfl) =
      s.π.app ⟨a⟩ ≫ coneSection (indexPoint a ⋙ G) (pointCone G a) := by
  rw [coneSection_restrict]
  let m : (Cone.whisker (indexPoint a) s : Cone ((indexPoint a ⋙ G) ⋙ F)) ⟶ pointCone G a :=
    { hom := s.π.app ⟨a⟩
      w _ := Category.comp_id _ }
  exact (hom_comp_coneSection (indexPoint a ⋙ G) m).symm

private theorem isIso_coneSection_discrete {s : Cone (G ⋙ F)} (hs : IsLimit s) :
    IsIso (coneSection G s) := by
  have (a : A) : IsIso (coneSection (indexPoint a ⋙ G) (pointCone (F := F) G a)) := by
    have : IsIso ((pointCone (F := F) G a).π.app star) := inferInstanceAs (IsIso (𝟙 _))
    exact isIso_coneSection_point _ _
  apply isIso_of_yoneda_map_bijective
  intro T
  constructor
  · intro k k' h
    refine hs.hom_ext fun ⟨a⟩ ↦ ?_
    have h' := congrArg (· ≫ sectionSpaceRestrictTo (relativeNerveProjection F)
      (nerveMap (indexPoint a)) (show nerveMap (indexPoint a) ≫ nerveMap G =
        nerveMap (indexPoint a ⋙ G) from rfl)) h
    change (k ≫ coneSection G s) ≫ _ = (k' ≫ coneSection G s) ≫ _ at h'
    rw [Category.assoc, Category.assoc, coneSection_restrict_index, ← Category.assoc,
      ← Category.assoc] at h'
    exact (cancel_mono _).1 h'
  · intro h
    let leg (a : A) : T ⟶ F.obj (G.obj ⟨a⟩) :=
      h ≫ sectionSpaceRestrictTo (relativeNerveProjection F) (nerveMap (indexPoint a))
        (show nerveMap (indexPoint a) ≫ nerveMap G = nerveMap (indexPoint a ⋙ G) from rfl) ≫
          inv (coneSection (indexPoint a ⋙ G) (pointCone (F := F) G a))
    let c : Cone (G ⋙ F) :=
      { pt := T
        π := Discrete.natTrans fun ⟨a⟩ ↦ leg a }
    refine ⟨hs.lift c, sections_ext G fun a ↦ ?_⟩
    change (hs.lift c ≫ coneSection G s) ≫ _ = _
    rw [Category.assoc, coneSection_restrict_index, ← Category.assoc, hs.fac]
    change leg a ≫ _ = _
    simp only [leg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Discrete

section Initial

private theorem twoOfThree : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem isLeftCofinal_nerveMap_initial {X : D} (hX : IsInitial X) :
    IsLeftCofinal (nerveMap ((Functor.const (Discrete PUnit.{u + 1})).obj X)) := by
  let Q := (Functor.const (Discrete PUnit.{u + 1})).obj X
  have hs : IsInitial star.{u} := IsInitial.ofUniqueHom (fun _ ↦ eqToHom (Subsingleton.elim _ _))
    fun _ _ ↦ Subsingleton.elim _ _
  have h₁ : leftAnodyneExtensions (nervePoint star.{u}) :=
    ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨hs⟩).leftAnodyneExtensions_point
  have h₂ : leftAnodyneExtensions (nervePoint X) :=
    ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨hX⟩).leftAnodyneExtensions_point
  have e : nervePoint star.{u} ≫ nerveMap Q = nervePoint X := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
      (Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    exact ComposableArrows.ext₀ rfl
  refine (isLeftCofinal_comp_iff (isLeftCofinal_of_leftAnodyne h₁) (nerveMap Q)).1 ?_
  rw [e]
  exact isLeftCofinal_of_leftAnodyne h₂

/-- Sections over the nerve of a category with an initial object are given by the value at the
initial object. -/
private theorem weakEquivalence_coneSection_initial (hF : ∀ c, (F.obj c).KanComplex)
    (H : D ⥤ C) {X : D} (hX : IsInitial X) (s : Cone (H ⋙ F)) [IsIso (s.π.app X)] :
    simplicialGeometricWeakEquivalences (coneSection H s) := by
  have := twoOfThree.{u}
  let Q := (Functor.const (Discrete PUnit.{u + 1})).obj X
  have hp := leftFibrations_relativeNerveProjection F hF
  let : (sectionSpace (relativeNerveProjection F) (nerveMap H)).KanComplex :=
    kanComplex_sectionSpace_left hp _
  let : (sectionSpace (relativeNerveProjection F) (nerveMap (Q ⋙ H))).KanComplex :=
    kanComplex_sectionSpace_left hp _
  have hr : simplicialGeometricWeakEquivalences (sectionSpaceRestrictTo
      (relativeNerveProjection F) (nerveMap Q)
        (show nerveMap Q ≫ nerveMap H = nerveMap (Q ⋙ H) from rfl)) :=
    (geometric_iff_homotopyInverse _).2
      ((isLeftCofinal_nerveMap_initial hX).hasSimplicialHomotopyInverse_restriction hp
        (nerveMap H))
  refine simplicialGeometricWeakEquivalences.of_postcomp _ _ hr ?_
  rw [coneSection_restrict]
  have : IsIso ((Cone.whisker Q s : Cone ((Q ⋙ H) ⋙ F)).π.app star) :=
    inferInstanceAs (IsIso (s.π.app X))
  have := isIso_coneSection_point (Q ⋙ H) (Cone.whisker Q s)
  exact MorphismProperty.of_isIso _ _

end Initial

end StrictKanProductCones

open StrictKanProductCones

variable {C : Type u} [SmallCategory C]

/-- Let `F` be a strict diagram of Kan complexes and let `t` be a cone in `C` on a discrete
diagram. The cone in `spaces` given by `t` and `F` is a limit cone exactly when the map from
the value of `F` at the cone point to the product of the values on the diagram is a weak homotopy
equivalence. -/
theorem isLimitDiagram_strictKanCone_discrete_iff {A : Type u} {G : Discrete A ⥤ C} (t : Cone G)
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) {s : Cone (G ⋙ F)} (hs : IsLimit s) :
    IsLimitDiagram (strictKanCone (nerveLeftCone t) F hF) ↔
      simplicialGeometricWeakEquivalences (hs.lift (F.mapCone t)) := by
  have := twoOfThree.{u}
  let U := Under.forget t.pt
  let G' : Discrete A ⥤ Under t.pt := t.toStructuredArrow ⋙ StructuredArrow.toUnder _ _
  let c : simplicialLeftCone (nerve (Discrete A)) ⟶ nerve (Under t.pt) := nerveLeftCone t.toUnder
  have hX : IsInitial (Under.mk (𝟙 t.pt)) := Under.mkIdInitial
  have hc : leftAnodyneExtensions (simplicialLeftConePoint.app _ ≫ c) := by
    rw [simplicialLeftConePoint_nerveLeftCone]
    exact ((isInitial_nerve_iff_nonempty_isInitial _).2 ⟨hX⟩).leftAnodyneExtensions_point
  have hcone : c ≫ nerveMap U = nerveLeftCone t := nerveLeftCone_nerveMap U t.toUnder
  have hp := leftFibrations_relativeNerveProjection F hF
  have h := isLimitDiagram_strictKanCone_comp_iff c hc (nerveMap U) F hF
  rw [hcone, simplicialLeftConeDiagram_nerveLeftCone] at h
  let : (sectionSpace (relativeNerveProjection F) (nerveMap U)).KanComplex :=
    kanComplex_sectionSpace_left hp _
  let : (sectionSpace (relativeNerveProjection F) (nerveMap G)).KanComplex :=
    kanComplex_sectionSpace_left hp _
  refine h.trans ((@geometric_iff_homotopyInverse _ _ (kanComplex_sectionSpace_left hp _)
    (kanComplex_sectionSpace_left hp _) _).symm.trans ?_)
  let s₀ : Cone (U ⋙ F) :=
    { pt := F.obj t.pt
      π :=
        { app X := F.map X.hom
          naturality X Y f := by
            change 𝟙 _ ≫ F.map Y.hom = F.map X.hom ≫ F.map f.right
            rw [Category.id_comp, ← F.map_comp, Under.w] } }
  have : IsIso (s₀.π.app (Under.mk (𝟙 t.pt))) := inferInstanceAs (IsIso (F.map (𝟙 t.pt)))
  have h₀ := weakEquivalence_coneSection_initial hF U hX s₀
  refine (simplicialGeometricWeakEquivalences.precomp_iff _ _ h₀).symm.trans ?_
  have e : coneSection U s₀ ≫ sectionSpaceRestrictTo (relativeNerveProjection F) (nerveMap G')
      (show nerveMap G' ≫ nerveMap U = nerveMap (G' ⋙ U) from rfl) =
        hs.lift (F.mapCone t) ≫ coneSection G s := by
    rw [coneSection_restrict]
    let m : F.mapCone t ⟶ s := { hom := hs.lift (F.mapCone t), w := hs.fac _ }
    exact (hom_comp_coneSection G m).symm
  refine (Iff.of_eq (congrArg (fun k ↦ simplicialGeometricWeakEquivalences k) e)).trans ?_
  have := isIso_coneSection_discrete G hs
  exact simplicialGeometricWeakEquivalences.postcomp_iff _ _
    (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _)

end

end HigherToposTheory
