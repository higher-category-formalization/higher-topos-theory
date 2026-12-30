module

public import HigherToposTheory.Chapter7.CompactOrbitTests
public import HigherToposTheory.Chapter7.FiniteInvariantStages
public import Mathlib.CategoryTheory.Presentable.Finite

/-! # Finite presentability of ordinary continuous discrete actions

For the ordinary G-set layer in [HTT Remark 7.1.6.14, IAS April 2017, p.716](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734),
the finite continuous discrete actions of a compact group are precisely the objects whose
covariant Hom functor preserves all small nonempty filtered colimits. Transition maps need
not be monic, and finite sources may be empty or nontransitive. We reuse the compact
fixed-point witness (`CompactOrbitTests`, Book #1596) on the conjugation action on finite
function powers together with the internal finite-invariant-stage presentation
(`FiniteInvariantStages`, Book #1598) for the converse. This covers the ordinary action
category rather than the full Pro-space or ∞-topos equivalence in the remark. -/

@[expose] public section
open CategoryTheory Limits Set
universe u
namespace HigherToposTheory.CompactContinuousProbes
open FiniteInvariantStages
variable {I G : Type u} [SmallCategory I] [IsFiltered I] [Group G] [TopologicalSpace G]

abbrev CAct (G : Type u) [Group G] [TopologicalSpace G] := (discreteContinuous G).FullSubcategory
abbrev carrierFunctor : CAct G ⥤ Type u :=
  (discreteContinuous G).ι ⋙ (evaluation _ _).obj (SingleObj.star G)

section Powers
variable (T : Type u) (F : I ⥤ Type u)

def power : I ⥤ Type u where
  obj i := T → F.obj i
  map f := ↾fun h t => F.map f (h t)
  map_id i := by ext h t; exact ConcreteCategory.congr_hom (F.map_id i) _
  map_comp f g := by ext h t; exact ConcreteCategory.congr_hom (F.map_comp f g) _

def powerCocone (c : Cocone F) : Cocone (power T F) where
  pt := T → c.pt
  ι := { app := fun i => ↾fun h t => c.ι.app i (h t)
         naturality := by
           intro i j f; ext h; funext t
           exact ConcreteCategory.congr_hom (c.w f) (h t) }

noncomputable def finitePower_isColimit [Finite T] (c : Cocone F) (hc : IsColimit c) :
    IsColimit (powerCocone T F c) := by
  classical
  letI := Fintype.ofFinite T
  apply Types.FilteredColimit.isColimitOf'
  · intro y
    choose i v hv using fun t : T => Types.jointly_surjective_of_isColimit hc (y t)
    obtain ⟨j, hJ⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
    let q (t : T) := (hJ (Finset.mem_image_of_mem i (Finset.mem_univ t))).some
    refine ⟨j, fun t => F.map (q t) (v t), funext fun t => ?_⟩
    exact (hv t).symm.trans (ConcreteCategory.congr_hom (c.w (q t)) _).symm
  · intro i x y h
    choose j a ha using fun t : T =>
      (Types.FilteredColimit.isColimit_eq_iff' hc (x t) (y t)).mp (congrFun h t)
    obtain ⟨k, f, b, hb⟩ := IsFiltered.wideSpan a
    refine ⟨k, f, funext fun t => ?_⟩
    change F.map f (x t) = F.map f (y t)
    rw [← hb t, F.map_comp]
    exact congrArg (fun z => F.map (b t) z) (ha t)
end Powers

abbrev actionDiagram (D : I ⥤ CAct G) := D ⋙ (discreteContinuous G).ι
abbrev underlying (D : I ⥤ CAct G) := D ⋙ carrierFunctor

def conjugate (X : CAct G) (D : I ⥤ CAct G) (g : G) :
    power (Carrier X.obj) (underlying D) ⟶ power (Carrier X.obj) (underlying D) where
  app i := ↾fun f x => act (D.obj i).obj g (f (act X.obj g⁻¹ x))
  naturality := by
    intro i j h
    ext f; funext x
    exact ((D.map h).hom.naturality_apply
      (X := SingleObj.star G) (Y := SingleObj.star G) g _).symm

lemma conjugate_fixed_iff (X : CAct G) {B : CAct G} (f : Carrier X.obj → Carrier B.obj) (g : G) :
    (fun x => act B.obj g (f (act X.obj g⁻¹ x))) = f ↔
      ∀ x, act B.obj g (f x) = f (act X.obj g x) := by
  have h₁ (x : Carrier X.obj) : act X.obj g⁻¹ (act X.obj g x) = x := by
    change CompactOrbitTests.act X.obj g⁻¹ (CompactOrbitTests.act X.obj g x) = x
    rw [← CompactOrbitTests.act_mul, inv_mul_cancel]
    exact ConcreteCategory.congr_hom (X.obj.map_id _) x
  have h₂ (x : Carrier X.obj) : act X.obj g (act X.obj g⁻¹ x) = x := by
    change CompactOrbitTests.act X.obj g (CompactOrbitTests.act X.obj g⁻¹ x) = x
    rw [← CompactOrbitTests.act_mul, mul_inv_cancel]
    exact ConcreteCategory.congr_hom (X.obj.map_id _) x
  constructor
  · intro he x; have e := congrFun he (act X.obj g x); simpa only [h₁] using e
  · intro he; funext x; simpa only [h₂] using he (act X.obj g⁻¹ x)

omit [IsFiltered I] in
lemma open_conjugate_stabilizer (X : CAct G) [Finite (Carrier X.obj)] (D : I ⥤ CAct G) (i : I)
    (f : Carrier X.obj → Carrier (D.obj i).obj) :
    IsOpen {g : G | (conjugate X D g).app i f = f} := by
  let B := D.obj i
  let : TopologicalSpace (Carrier B.obj) := ⊥
  let : DiscreteTopology (Carrier B.obj) := ⟨rfl⟩
  let : TopologicalSpace (Carrier X.obj) := ⊥
  let : DiscreteTopology (Carrier X.obj) := ⟨rfl⟩
  let V (x : Carrier X.obj) := {g : G | act B.obj g (f x) = f (act X.obj g x)}
  have hV (x : Carrier X.obj) : IsOpen (V x) := by
    let Z : Set (Carrier B.obj × Carrier B.obj) := {p | p.1 = p.2}
    exact (isOpen_discrete Z).preimage ((B.property (f x)).prodMk
      ((continuous_of_discreteTopology (f := f)).comp (X.property x)))
  have e : {g : G | (conjugate X D g).app i f = f} = ⋂ x, V x := by
    ext g
    rw [mem_iInter]; exact conjugate_fixed_iff X (B := B) f g
  exact e ▸ isOpen_iInter_of_finite hV

noncomputable def internalCocone (D : I ⥤ CAct G) : Cocone D where
  pt := ⟨(pointwiseCocone (actionDiagram D)).pt, fun x =>
    CompactOrbitTests.continuous_colimOrbit (actionDiagram D) (fun i => (D.obj i).property) x⟩
  ι := { app := fun i => ObjectProperty.homMk ((pointwiseCocone (actionDiagram D)).ι.app i)
         naturality := by
           intro i j f; apply ObjectProperty.hom_ext
           exact (pointwiseCocone (actionDiagram D)).w f }

noncomputable def internalIsColimit (D : I ⥤ CAct G) : IsColimit (internalCocone D) :=
  isColimitOfReflects (discreteContinuous G).ι (pointwiseIsColimit (actionDiagram D))

noncomputable def carrierCoconeIsColimit (D : I ⥤ CAct G) :
    IsColimit ((carrierFunctor (G := G)).mapCocone (internalCocone D)) :=
  (IsColimit.equivOfNatIsoOfIso
    (Functor.associator D (discreteContinuous G).ι
      ((evaluation (SingleObj G) (Type u)).obj (SingleObj.star G))).symm
    (((evaluation (SingleObj G) (Type u)).obj (SingleObj.star G)).mapCocone
      (pointwiseCocone (actionDiagram D)))
    ((carrierFunctor (G := G)).mapCocone (internalCocone D))
    (Cocone.ext (Iso.refl _) (fun _ => Category.comp_id _)))
    (isColimitOfPreserves ((evaluation (SingleObj G) (Type u)).obj (SingleObj.star G))
      (pointwiseIsColimit (actionDiagram D)))

theorem carrierFunctor_preservesColimit (D : I ⥤ CAct G) :
    PreservesColimit D (carrierFunctor (G := G)) :=
  preservesColimit_of_preserves_colimit_cocone (internalIsColimit D) (carrierCoconeIsColimit D)

variable (X : CAct G) [Finite (Carrier X.obj)] [CompactSpace G] (D : I ⥤ CAct G)

abbrev homFn {Y : CAct G} (h : X ⟶ Y) : Carrier X.obj → Carrier Y.obj := fun x => h.hom.app _ x

def asHom {Y : CAct G} (f : Carrier X.obj → Carrier Y.obj)
    (hf : ∀ g x, act Y.obj g (f x) = f (act X.obj g x)) : X ⟶ Y :=
  ObjectProperty.homMk (SingleObj.natTrans (↾f) (fun g => by ext x; exact (hf g x).symm))

omit [Finite (Carrier X.obj)] [CompactSpace G] in
lemma homFn_inj {Y : CAct G} (h k : X ⟶ Y) (e : homFn X h = homFn X k) : h = k := by
  apply ObjectProperty.hom_ext
  ext _ x
  exact congrFun e x

noncomputable def operatorAtLimit (g : G) (f : Carrier X.obj → Carrier (internalCocone D).pt.obj) :
    Carrier X.obj → Carrier (internalCocone D).pt.obj :=
  fun x => act (internalCocone D).pt.obj g (f (act X.obj g⁻¹ x))

noncomputable abbrev powerTarget := powerCocone (Carrier X.obj) (underlying D) (colimit.cocone _)

omit [Finite (Carrier X.obj)] [CompactSpace G] [IsFiltered I] in
lemma stage_conjugate (g : G) (j : I) (z : Carrier X.obj → Carrier (D.obj j).obj) :
    operatorAtLimit X D g ((powerTarget X D).ι.app j z) =
      (powerTarget X D).ι.app j ((conjugate X D g).app j z) := by
  funext x
  exact CompactOrbitTests.equivariant_inclusion (actionDiagram D) g j _

noncomputable def homCocone_isColimit :
    IsColimit ((coyoneda.obj (Opposite.op X)).mapCocone (internalCocone D)) := by
  let c := powerTarget X D
  let hc := finitePower_isColimit (Carrier X.obj) (underlying D)
    (colimit.cocone _) (colimit.isColimit _)
  apply Types.FilteredColimit.isColimitOf'
  · intro φ
    let p := homFn X φ
    obtain ⟨i, f, hf⟩ := Types.jointly_surjective_of_isColimit hc p
    have fixed (g : G) (_ : g ∈ (Set.univ : Set G)) :
        operatorAtLimit X D g (c.ι.app i f) = c.ι.app i f := by
      rw [hf]
      apply (conjugate_fixed_iff X (B := (internalCocone D).pt) p g).mpr
      exact fun x => (φ.hom.naturality_apply
        (X := SingleObj.star G) (Y := SingleObj.star G) g x).symm
    obtain ⟨j, q, hq⟩ := CompactOrbitTests.eventually_fixed
      (power (Carrier X.obj) (underlying D))
      (conjugate X D) Set.univ c (operatorAtLimit X D) (stage_conjugate X D) hc
      isCompact_univ (open_conjugate_stabilizer X D) fixed
    let w := (power (Carrier X.obj) (underlying D)).map q f
    let ψ := asHom X w (fun g =>
      (conjugate_fixed_iff X (B := D.obj j) w g).mp (hq g (Set.mem_univ g)))
    refine ⟨j, ψ, homFn_inj X _ _ ?_⟩
    exact hf.symm.trans (ConcreteCategory.congr_hom (c.w q) f).symm
  · intro i φ ψ he
    have h : c.ι.app i (homFn X φ) = c.ι.app i (homFn X ψ) := congrArg (homFn X) he
    obtain ⟨j, q, hq⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc _ _).mp h
    exact ⟨j, q, homFn_inj X _ _ hq⟩

theorem finite_preserves : PreservesColimit D (coyoneda.obj (Opposite.op X)) :=
  preservesColimit_of_preserves_colimit_cocone (internalIsColimit D) (homCocone_isColimit X D)

/-- Quantifies over all small nonempty filtered shapes in `CAct G`, not merely directed subobject
unions. -/
def PreservesSmallFilteredProbes (P : CAct G) : Prop :=
  ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (E : J ⥤ CAct G),
    PreservesColimit E (coyoneda.obj (Opposite.op P))

omit [Finite (Carrier X.obj)] [CompactSpace G] in
theorem preservesSmallFilteredProbes_iff_preservesFilteredColimits :
    PreservesSmallFilteredProbes X ↔
      PreservesFilteredColimits (coyoneda.obj (Opposite.op X)) := by
  constructor
  · intro h
    exact ⟨fun J _ _ => ⟨fun {E} => h J E⟩⟩
  · intro _ J _ _ E
    exact inferInstance

theorem preservesFilteredColimits_coyoneda :
    PreservesFilteredColimits (coyoneda.obj (Opposite.op X)) :=
  ⟨fun _ _ _ => ⟨fun {E} => finite_preserves X E⟩⟩

theorem isFinitelyPresentable_of_finite : IsFinitelyPresentable.{u} X :=
  isFinitelyPresentable_iff_preservesFilteredColimits.mpr (preservesFilteredColimits_coyoneda X)

omit [Finite (Carrier X.obj)] in
theorem preservesSmallFilteredProbes_iff_finite :
    PreservesSmallFilteredProbes X ↔ Finite (Carrier X.obj) := by
  constructor
  · intro h
    let := h _ (continuousStages X)
    exact finite_of_preserves_own_presentation X
  · intro _ J _ _ E
    exact finite_preserves X E

omit [Finite (Carrier X.obj)] in
theorem preservesFilteredColimits_coyoneda_iff_finite :
    PreservesFilteredColimits (coyoneda.obj (Opposite.op X)) ↔ Finite (Carrier X.obj) :=
  (preservesSmallFilteredProbes_iff_preservesFilteredColimits X).symm.trans
    (preservesSmallFilteredProbes_iff_finite X)

omit [Finite (Carrier X.obj)] in
theorem finite_iff_preservesFilteredColimits_coyoneda :
    Finite (Carrier X.obj) ↔ PreservesFilteredColimits (coyoneda.obj (Opposite.op X)) :=
  (preservesFilteredColimits_coyoneda_iff_finite X).symm

omit [Finite (Carrier X.obj)] in
theorem isFinitelyPresentable_iff_finite :
    IsFinitelyPresentable.{u} X ↔ Finite (Carrier X.obj) :=
  isFinitelyPresentable_iff_preservesFilteredColimits.trans
    (preservesFilteredColimits_coyoneda_iff_finite X)

omit [Finite (Carrier X.obj)] in
theorem finite_iff_isFinitelyPresentable :
    Finite (Carrier X.obj) ↔ IsFinitelyPresentable.{u} X :=
  (isFinitelyPresentable_iff_finite X).symm

end HigherToposTheory.CompactContinuousProbes
