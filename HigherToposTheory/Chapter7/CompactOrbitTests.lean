module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Compactness.Compact

/-! # Compact orbit tests for continuous discrete group actions

For [HTT Remark 7.1.6.14, IAS April 2017, p.716](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734),
model the ordinary continuous-discrete action layer, not the full equivalence of ∞-topoi.
The functor of maps from the actual (possibly non-normal) orbit G/U preserves filtered
colimits of continuous discrete actions if U is compact. For open U in compact G this
is a continuous orbit and compactness is automatic. The proof uses a directed open cover
by stabilizers at *single stages*, and so does not need injective transition maps or
finite generation. The stage formula characterizes the actual comparison on every coset. -/

@[expose] public section
open CategoryTheory Limits Set
universe v u w
namespace HigherToposTheory.CompactOrbitTests
variable {J : Type u} [Category.{v} J] {G : Type w} [TopologicalSpace G]
variable (F : J ⥤ Type u) (a : G → (F ⟶ F)) (K : Set G)

/-- The diagram of points fixed by all the specified operators. -/
def fixedDiagram : J ⥤ Type u where
  obj j := {x : F.obj j // ∀ g ∈ K, (a g).app j x = x}
  map f := ↾fun x => ⟨F.map f x.val, fun g hg =>
    ((a g).naturality_apply f x.val).trans (congrArg (fun t => F.map f t) (x.2 g hg))⟩
  map_id j := by ext x; exact ConcreteCategory.congr_hom (F.map_id j) x.val
  map_comp f h := by ext x; exact ConcreteCategory.congr_hom (F.map_comp f h) x.val

variable (c : Cocone F) (aLim : G → c.pt → c.pt)
variable (hc : ∀ g j (x : F.obj j), aLim g (c.ι.app j x) = c.ι.app j ((a g).app j x))

def fixedCocone : Cocone (fixedDiagram F a K) where
  pt := {x : c.pt // ∀ g ∈ K, aLim g x = x}
  ι := {
    app j := ↾fun x => ⟨c.ι.app j x.val, fun g hg =>
      (hc g j x.val).trans (congrArg (fun t => c.ι.app j t) (x.2 g hg))⟩
    naturality := by
      intro i j f
      ext x
      apply Subtype.ext
      change c.ι.app j (F.map f x.val) = c.ι.app i x.val
      exact ConcreteCategory.congr_hom (c.w f) x.val }

variable [IsFilteredOrEmpty J]

include hc in
/-- A simultaneous eventual witness, rather than an individually chosen stage for
each group element. The cover is indexed by *actual* arrows out of i. -/
theorem eventually_fixed (hcol : IsColimit c) (hK : IsCompact K)
    (ho : ∀ j (z : F.obj j), IsOpen {g : G | (a g).app j z = z})
    {i : J} {x : F.obj i} (hx : ∀ g ∈ K, aLim g (c.ι.app i x) = c.ι.app i x) :
    ∃ (j : J) (f : i ⟶ j), ∀ g ∈ K, (a g).app j (F.map f x) = F.map f x := by
  let Q := Σ j : J, i ⟶ j
  have : Nonempty Q := ⟨⟨i, 𝟙 i⟩⟩
  let V : Q → Set G := fun q => {g | (a g).app q.1 (F.map q.2 x) = F.map q.2 x}
  have hV : ∀ q, IsOpen (V q) := fun q => ho q.1 (F.map q.2 x)
  have cover : K ⊆ ⋃ q, V q := by
    intro g hg
    have eq := (hc g i x).symm.trans (hx g hg)
    obtain ⟨j,f,hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcol _ _).mp eq
    exact mem_iUnion.mpr ⟨⟨j,f⟩, ((a g).naturality_apply f x).trans hf⟩
  have incr (q : Q) {k : J} (u : q.1 ⟶ k) : V q ⊆ V ⟨k, q.2 ≫ u⟩ := by
    intro g hg
    change (a g).app k (F.map (q.2 ≫ u) x) = F.map (q.2 ≫ u) x
    rw [F.map_comp]
    exact ((a g).naturality_apply u _).trans (congrArg (fun t => F.map u t) hg)
  have directed : Directed (· ⊆ ·) V := by
    intro q r
    obtain ⟨k,u,v,huv⟩ := IsFiltered.span q.2 r.2
    refine ⟨⟨k,q.2 ≫ u⟩,incr q u,?_⟩
    rw [huv]
    exact incr r v
  obtain ⟨⟨j,f⟩, h⟩ := hK.elim_directed_cover V hV cover directed
  exact ⟨j,f,fun g hg => h hg⟩

noncomputable def fixedCoconeIsColimit (hcol : IsColimit c) (hK : IsCompact K)
    (ho : ∀ j (z : F.obj j), IsOpen {g : G | (a g).app j z = z}) :
    IsColimit (fixedCocone F a K c aLim hc) := by
  apply Types.FilteredColimit.isColimitOf' (fixedDiagram F a K)
  · intro y
    obtain ⟨i,x,hx⟩ := Types.jointly_surjective_of_isColimit hcol y.val
    obtain ⟨j,f,hf⟩ := eventually_fixed F a K c aLim hc hcol hK ho
      (i := i) (x := x) (fun g hg => by rw [hx]; exact y.2 g hg)
    refine ⟨j,⟨F.map f x,hf⟩, Subtype.ext ?_⟩
    exact hx.symm.trans (ConcreteCategory.congr_hom (c.w f) x).symm
  · intro i x y h
    have h' : c.ι.app i x.val = c.ι.app i y.val := congrArg Subtype.val h
    obtain ⟨k,f,he⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcol _ _).mp h'
    exact ⟨k,f,Subtype.ext he⟩

section ContinuousActions
variable {I : Type u} [SmallCategory I] [Group G]

abbrev underlying (D : I ⥤ SingleObj G ⥤ Type u) := D.flip.obj (SingleObj.star G)

abbrev opAt (D : I ⥤ SingleObj G ⥤ Type u) (g : G) : underlying D ⟶ underlying D :=
  D.flip.map g

/-- The literal functor BG → Set given by the componentwise colimit of the diagram. -/
noncomputable abbrev colimAction (D : I ⥤ SingleObj G ⥤ Type u) : SingleObj G ⥤ Type u :=
  D.flip ⋙ colim

noncomputable abbrev colimOp (D : I ⥤ SingleObj G ⥤ Type u) (g : G) :
    colimit (underlying D) → colimit (underlying D) :=
  fun x => (colimAction D).map g x

omit [TopologicalSpace G] in
theorem equivariant_inclusion (D : I ⥤ SingleObj G ⥤ Type u) (g : G) (i : I) (x : (underlying D).obj i) :
    colimOp D g (colimit.ι (underlying D) i x) = colimit.ι (underlying D) i ((opAt D g).app i x) :=
  ConcreteCategory.congr_hom (colimit.ι_map (opAt D g) i) x

/-- For discrete fibers, continuity is precisely continuity of each orbit map with
the discrete topology on its target. -/
def ContinuousDiscrete (D : I ⥤ SingleObj G ⥤ Type u) : Prop :=
  ∀ i (x : (underlying D).obj i), @Continuous G _ _ ⊥ (fun g => (opAt D g).app i x)

theorem continuous_colimOrbit (D : I ⥤ SingleObj G ⥤ Type u) (hD : ContinuousDiscrete D)
    (x : colimit (underlying D)) : @Continuous G _ _ ⊥ (fun g => colimOp D g x) := by
  obtain ⟨i,y,rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (underlying D)) x
  let : TopologicalSpace ((underlying D).obj i) := ⊥
  let : DiscreteTopology ((underlying D).obj i) := ⟨rfl⟩
  let : TopologicalSpace (colimit (underlying D)) := ⊥
  change @Continuous G _ _ ⊥ (fun g => colimOp D g (colimit.ι (underlying D) i y))
  simp only [equivariant_inclusion]
  exact (continuous_of_discreteTopology (f := fun z => colimit.ι (underlying D) i z)).comp (hD i y)

theorem open_stabilizers (D : I ⥤ SingleObj G ⥤ Type u) (hD : ContinuousDiscrete D)
    (i : I) (x : (underlying D).obj i) : IsOpen {g : G | (opAt D g).app i x = x} := by
  let : TopologicalSpace ((underlying D).obj i) := ⊥
  let : DiscreteTopology ((underlying D).obj i) := ⟨rfl⟩
  exact (isOpen_discrete ({x} : Set _)).preimage (hD i x)

noncomputable def fixedComparison (D : I ⥤ SingleObj G ⥤ Type u) (K : Set G) :
    colimit (fixedDiagram (underlying D) (opAt D) K) ⟶
      {x : colimit (underlying D) // ∀ g ∈ K, colimOp D g x = x} :=
  colimit.desc _ (fixedCocone _ (opAt D) K (colimit.cocone _) _ (equivariant_inclusion D))

omit [TopologicalSpace G] in
theorem comparison_at_stage (D : I ⥤ SingleObj G ⥤ Type u) (K : Set G) (i : I)
    (x : (fixedDiagram (underlying D) (opAt D) K).obj i) :
    (fixedComparison D K (colimit.ι (fixedDiagram (underlying D) (opAt D) K) i x)).val = colimit.ι (underlying D) i x.val :=
  congrArg Subtype.val (ConcreteCategory.congr_hom (colimit.ι_desc
    (fixedCocone _ (opAt D) K (colimit.cocone _) _ (equivariant_inclusion D)) i) x)

theorem isIso_fixedComparison [IsFilteredOrEmpty I] (D : I ⥤ SingleObj G ⥤ Type u) (hD : ContinuousDiscrete D)
    (K : Set G) (hK : IsCompact K) : IsIso (fixedComparison D K) := by
  let h := fixedCoconeIsColimit (underlying D) (opAt D) K (colimit.cocone _) _ (equivariant_inclusion D)
    (colimit.isColimit _) hK (open_stabilizers D hD)
  exact (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) h).isIso_hom

end ContinuousActions

section Orbits
variable {H : Type u} [Group H]

/-- The coset action on the genuine orbit, without a normality hypothesis.
Defined on representatives by the quotient's own left-cancellation lemma. -/
def orbitFunctor (U : Subgroup H) : SingleObj H ⥤ Type u where
  obj _ := H ⧸ U
  map g := ↾Quotient.map' (fun h : H => g*h) (fun x y h =>
    Quotient.exact' ((QuotientGroup.mk_mul_left_cancel_iff (a := g)).mpr (Quotient.sound' h)))
  map_id _ := by
    ext q
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q
    change (QuotientGroup.mk (1*h) : H ⧸ U) = QuotientGroup.mk h
    rw [one_mul]
  map_comp f g := by
    ext q
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q
    change (QuotientGroup.mk ((g*f)*h) : H ⧸ U) = QuotientGroup.mk (g*(f*h))
    rw [mul_assoc]

abbrev act (A : SingleObj H ⥤ Type u) (g : H) :=
  fun x : A.obj (SingleObj.star H) => A.map (X := SingleObj.star H) (Y := SingleObj.star H) g x

lemma act_mul (A : SingleObj H ⥤ Type u) (g h : H) (x : A.obj (SingleObj.star H)) :
    act A (g*h) x = act A g (act A h x) :=
  ConcreteCategory.congr_hom (A.map_comp (X := SingleObj.star H) (Y := SingleObj.star H)
    (Z := SingleObj.star H) h g) x

def evalBase (U : Subgroup H) (A : SingleObj H ⥤ Type u) (η : orbitFunctor U ⟶ A) :
    {x : A.obj (SingleObj.star H) // ∀ g ∈ U, act A g x = x} := by
  refine ⟨η.app _ (QuotientGroup.mk 1),fun g hg => ?_⟩
  have e := (η.naturality_apply (X := SingleObj.star H) (Y := SingleObj.star H) g (QuotientGroup.mk 1)).symm
  change act A g _ = η.app _ (QuotientGroup.mk (g*1)) at e
  have em : (QuotientGroup.mk (g*1) : H ⧸ U) = QuotientGroup.mk 1 := by
    simpa using QuotientGroup.mk_mul_of_mem (1:H) hg
  exact e.trans (congrArg (fun z => η.app _ z) em)

def fromFixed (U : Subgroup H) (A : SingleObj H ⥤ Type u)
    (x : {x : A.obj (SingleObj.star H) // ∀ g ∈ U, act A g x = x}) : orbitFunctor U ⟶ A :=
  SingleObj.natTrans (↾(fun q : H ⧸ U => Quotient.liftOn' q (fun h => act A h x.val) (by
    intro h k rel
    have h' := x.2 (h⁻¹*k) (QuotientGroup.leftRel_apply.mp rel)
    calc
      act A h x.val = act A h (act A (h⁻¹*k) x.val) := congrArg (act A h) h'.symm
      _ = act A (h*(h⁻¹*k)) x.val := (act_mul A _ _ _).symm
      _ = act A k x.val := by rw [mul_inv_cancel_left]))) (by
    intro a
    ext q
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q
    exact act_mul A a h x.val)

/-- Evaluation at the identity coset represents subgroup-fixed points by
the actual transitive G-set, not a type of abstract fixed-point data. -/
def orbitRepresentable (U : Subgroup H) (A : SingleObj H ⥤ Type u) :
    (orbitFunctor U ⟶ A) ≃ {x : A.obj (SingleObj.star H) // ∀ g ∈ U, A.map g x = x} where
  toFun := evalBase U A
  invFun := fromFixed U A
  left_inv η := by
    ext i q
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q
    have e := (η.naturality_apply (X := SingleObj.star H) (Y := i) h (QuotientGroup.mk 1)).symm
    change act A h (η.app _ (QuotientGroup.mk 1)) = η.app i (QuotientGroup.mk (h*1)) at e
    change act A h (η.app _ (QuotientGroup.mk 1)) = η.app i (QuotientGroup.mk h)
    simpa using e
  right_inv x := by
    apply Subtype.ext
    change act A 1 x.val = x.val
    exact ConcreteCategory.congr_hom (A.map_id (SingleObj.star H)) x.val

end Orbits

section Comparison
variable {H : Type u} [Group H] [TopologicalSpace H]
variable {I : Type u} [SmallCategory I]
variable (D : I ⥤ SingleObj H ⥤ Type u) (U : Subgroup H)

abbrev orbitMaps := D ⋙ coyoneda.obj (Opposite.op (orbitFunctor U))

def orbitFixedIso : orbitMaps D U ≅ fixedDiagram (underlying D) (opAt D) (U : Set H) :=
  NatIso.ofComponents (fun i => (orbitRepresentable U (D.obj i)).toIso) (by
    intro i j f
    ext η
    rfl)

noncomputable def orbitComparison : colimit (orbitMaps D U) ⟶ (orbitFunctor U ⟶ colimAction D) :=
  (colim.mapIso (orbitFixedIso D U)).hom ≫ fixedComparison D (U : Set H) ≫
    (orbitRepresentable U (colimAction D)).toIso.inv

theorem isIso_orbitComparison [IsFilteredOrEmpty I] (hD : ContinuousDiscrete D)
    (hU : IsCompact (U : Set H)) : IsIso (orbitComparison D U) := by
  let := isIso_fixedComparison D hD _ hU
  dsimp only [orbitComparison]
  infer_instance

omit [TopologicalSpace H] in
theorem orbitComparison_at_stage (i : I) (η : orbitFunctor U ⟶ D.obj i) (q : H ⧸ U) :
    (orbitComparison D U (colimit.ι (orbitMaps D U) i η)).app (SingleObj.star H) q =
      colimit.ι (underlying D) i (η.app (SingleObj.star H) q) := by
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective q
  have hi := ConcreteCategory.congr_hom (colimit.ι_map (orbitFixedIso D U).hom i) η
  have hc := comparison_at_stage D (U : Set H) i ((orbitFixedIso D U).hom.app i η)
  change colimOp D h ((fixedComparison D (U : Set H)
    ((colim.mapIso (orbitFixedIso D U)).hom (colimit.ι (orbitMaps D U) i η))).val) = _
  change (colim.mapIso (orbitFixedIso D U)).hom (colimit.ι (orbitMaps D U) i η) =
    colimit.ι (fixedDiagram (underlying D) (opAt D) (U : Set H)) i ((orbitFixedIso D U).hom.app i η) at hi
  rw [hi, hc, equivariant_inclusion]
  apply congrArg (fun z => colimit.ι (underlying D) i z)
  have e := (η.naturality_apply (X := SingleObj.star H) (Y := SingleObj.star H) h (QuotientGroup.mk 1)).symm
  change act (D.obj i) h (η.app _ (QuotientGroup.mk 1)) = η.app _ (QuotientGroup.mk (h*1)) at e
  change act (D.obj i) h (η.app _ (QuotientGroup.mk 1)) = η.app _ (QuotientGroup.mk h)
  simpa using e

/-- The coset orbit is an actual continuous discrete action whenever U is open.
Continuity is tested on the individual fibers of the map into the discrete set. -/
theorem continuous_orbitFunctor [ContinuousMul H] (hU : IsOpen (U : Set H)) (q : H ⧸ U) :
    @Continuous H (H ⧸ U) _ ⊥ (fun g : H =>
      (orbitFunctor U).map (X := SingleObj.star H) (Y := SingleObj.star H) g q) := by
  let : TopologicalSpace (H ⧸ U) := ⊥
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective q
  apply continuous_def.mpr
  intro V _
  let W (h : H) : Set H := (fun g : H => h⁻¹ * (g * k)) ⁻¹' (U : Set H)
  have ho (h : H) : IsOpen (W h) :=
    hU.preimage (continuous_const.mul (continuous_id.mul continuous_const))
  have hEq : (fun g : H => (orbitFunctor U).map (X := SingleObj.star H) (Y := SingleObj.star H)
      g (QuotientGroup.mk k)) ⁻¹' V = ⋃ h : {h : H // QuotientGroup.mk h ∈ V}, W h.val := by
    ext g
    constructor
    · intro hg
      refine mem_iUnion.mpr ⟨⟨g*k,hg⟩,?_⟩
      exact QuotientGroup.eq.mp (rfl : (QuotientGroup.mk (g*k) : H ⧸ U) = QuotientGroup.mk (g*k))
    · intro hg
      obtain ⟨h, hh⟩ := mem_iUnion.mp hg
      change QuotientGroup.mk (g*k) ∈ V
      exact (QuotientGroup.eq.mpr hh : (QuotientGroup.mk h.val : H ⧸ U) = QuotientGroup.mk (g*k)) ▸ h.2
  exact hEq.symm ▸ (isOpen_iUnion fun h : {h : H // QuotientGroup.mk h ∈ V} => ho h.val)

/-- Specialization to the open orbit tests used with profinite groups in HTT.
Compactness of the subgroup also follows as the closed fiber of the discrete
coset map; there is no algebraic finite-generation assumption on U. -/
theorem isIso_openOrbitComparison [CompactSpace H] [ContinuousMul H] [IsFilteredOrEmpty I]
    (hD : ContinuousDiscrete D) (hU : IsOpen (U : Set H)) : IsIso (orbitComparison D U) := by
  let : TopologicalSpace (H ⧸ U) := ⊥
  let : DiscreteTopology (H ⧸ U) := ⟨rfl⟩
  have he : (U : Set H) =
      (fun g : H => (orbitFunctor U).map (X := SingleObj.star H) (Y := SingleObj.star H)
        g (QuotientGroup.mk 1)) ⁻¹' ({QuotientGroup.mk 1} : Set (H ⧸ U)) := by
    ext g
    change g ∈ U ↔ (QuotientGroup.mk (g*1) : H ⧸ U) = QuotientGroup.mk 1
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  apply isIso_orbitComparison D U hD
  rw [he]
  exact ((isClosed_singleton (x := (QuotientGroup.mk 1 : H ⧸ U))).preimage
    (continuous_orbitFunctor U hU (QuotientGroup.mk 1))).isCompact

end Comparison

end HigherToposTheory.CompactOrbitTests
