import type { ComponentType, ReactNode } from 'react';
import { useLeanForm, type Kind, type Props } from './context.js';
import type * as FormsReact from './protocol/FormsReact.js';

export function Render({ component }: { component: FormsReact.Component }): ReactNode {
  const { components } = useLeanForm();
  const [kind, props] = entry(component);
  const Component = components[kind] as ComponentType<object>;
  return <Component {...props} />;
}

export function Children({ components }: { components: FormsReact.Component[] }) {
  return components.map((component, index) => <Render key={key(component, index)} component={component} />);
}

function entry(component: FormsReact.Component): [Kind, object] {
  return Object.entries(component)[0] as [Kind, object];
}

/** Whether the `name` prop identifies a kind; checked against the generated props. */
const named = {
  textField: true,
  checkbox: true,
  choice: true,
  choices: true,
  combobox: false,
  output: false,
  button: false,
  tabBar: true,
  hostWidget: true,
  group: false,
  table: false,
  page: false,
  statusMarker: false,
} as const satisfies { [K in Kind]: Props<K> extends { name: string } ? true : false };

/** Fields and list rows keep their identity, and focus, when siblings appear or disappear. */
function key(component: FormsReact.Component, index: number): string {
  if ('group' in component && component.group.key) return `group:${component.group.key}`;
  if ('combobox' in component) return `combobox:${component.combobox.choice.name}`;
  const [kind, props] = entry(component);
  return named[kind] ? `${kind}:${(props as { name: string }).name}` : `${kind}#${index}`;
}
